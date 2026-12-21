// Separate CLI for reviewable HTTASK01 tasks. No inference result or
// proposed target from the trace reader can make "check" succeed.
#include "task_trace.hpp"
#include <cerrno>
#include <cstdio>
#include <fcntl.h>
#include <system_error>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

namespace task {
using std::cout;
using std::cerr;
static constexpr View magic="HTTASK01";
static const char *axiom_names[]={"eta","choice","infinity"};

[[noreturn]] static void io_error(const char *path) {
    throw std::system_error(errno,std::generic_category(),path);
}

struct Mapping {
    View bytes;
    explicit Mapping(const char *path) {
        int fd=open(path,O_RDONLY);
        if (fd<0) io_error(path);
        struct stat st;
        if (fstat(fd,&st)) io_error(path);
        require(S_ISREG(st.st_mode),"expected regular file");
        require(st.st_size>0,"empty input file");
        void *p=mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
        if (p==MAP_FAILED) io_error(path);
        if (close(fd)) io_error(path);
        bytes=View(static_cast<const char *>(p),st.st_size);
    }
    ~Mapping() { munmap(const_cast<char *>(bytes.data()),bytes.size()); }
    Mapping(const Mapping &)=delete;
};

// Copy to owned, aligned storage before validation. Only these words go
// into the call. HTTASK01 and the x86-64 host are both little-endian.
static Rows load(const char *path) {
    Mapping file(path);
    View s=file.bytes;
    require(s.substr(0,8)==magic,"bad HTTASK01 header");
    s.remove_prefix(8);
    auto count=[&]() {
        uint64_t n;
        require(s.size()>=8,"truncated length");
        memcpy(&n,s.data(),8);
        s.remove_prefix(8);
        return n;
    };
    uint64_t pins=count();
    require(pins<s.size()/10,"invalid pin count or truncated task");
    Rows rows;
    for (size_t i=0;i<=pins;i++) {
        auto n=count();
        require(n && n<=s.size()/2,"empty or truncated task vector");
        rows.emplace_back(n);
        memcpy(rows.back().data(),s.data(),2*n);
        s.remove_prefix(2*n);
    }
    require(s.empty(),"trailing bytes in task");
    return rows;
}

static void save(const char *path,const Rows &rows) {
    // Refuse to overwrite a previously reviewed file, even via a symlink.
    FILE *f=fopen(path,"wbx");
    if (!f) io_error(path);
    uint64_t n=rows.size()-1;
    bool ok=fwrite(magic.data(),8,1,f)==1 && fwrite(&n,8,1,f)==1;
    for (auto &row:rows) {
        n=row.size();
        ok=ok && fwrite(&n,8,1,f)==1 && fwrite(row.data(),2,n,f)==n;
    }
    if (fclose(f) || !ok) io_error(path);
}

enum class Display { none, exact, infix };

struct Review {
    Symbols missing, axiom_only;
    std::vector<string> labels;
    explicit Review(const Rows &rows,Display mode=Display::none) {
        bool show=mode!=Display::none;
        auto display=[&](const Formula &f) {
            if (mode==Display::infix) f.infix(cout);
            else f.print(cout);
        };
        std::map<string,size_t> arity;
        Symbols uses, policy, defined;
        string where="goal";
        try {
            Formula goal(rows.front(),arity);
            uses=goal.statement();
            if (show) { cout<<"goal "; display(goal); }
            for (size_t i=0;i<3;i++) {
                where=string("axiom ")+axiom_names[i];
                auto v=ht_standard[i];
                Words words(v.words,v.words+v.count);
                Formula ax(words,arity);
                auto refs=ax.statement();
                policy.insert(refs.begin(),refs.end());
                if (show) { cout<<where<<" "; display(ax); }
            }
            for (size_t i=1;i<rows.size();i++) {
                where="pin "+std::to_string(i);
                Formula pin(rows[i],arity);
                Entry entry=pin.declaration();
                uses.insert(entry.uses.begin(),entry.uses.end());
                for (const string &key:entry.defines)
                    require(defined.insert(key).second,"duplicate pin for "+label(key));
                labels.push_back(label(*entry.defines.begin()));
                if (show) { cout<<where<<" "<<labels.back()<<" "; display(pin); }
            }
        } catch (const std::invalid_argument &e) {
            throw std::invalid_argument(where+": "+e.what());
        }
        for (auto &s:uses) if (!defined.count(s)) missing.insert(s);
        for (auto &s:policy)
            if (!defined.count(s) && !missing.count(s)) axiom_only.insert(s);
        auto &out=show ? cout : cerr;
        for (const auto &s:missing) out<<"unpinned dependency: "<<label(s)<<"\n";
        if (!axiom_only.empty()) {
            out<<"unpinned (axiom only):";
            for (const auto &s:axiom_only) out<<" "<<std::quoted(s.substr(1));
            out<<"\n";
        }
    }
    void strict() const {
        require(missing.empty(),"missing declaration pins (review with show)");
    }
};

static struct vector descriptor(const Words &ws) { return {ws.data(),ws.size()}; }

static void diagnose(View data,const Rows &rows,const Review &review,file_result result) {
    cerr<<"rejected: "<<result.claims<<" claims stored, "<<result.required<<" pins left";
    if (result.required && result.required<=review.labels.size()) {
        size_t i=review.labels.size()-result.required;
        cerr<<" (next pin "<<i+1<<", "<<review.labels[i]<<")";
    }
    cerr<<"\n";
    // Best effort only. Never reinterpret a rejection as acceptance.
    Trace trace(data);
    try {
        trace.read();
        if (trace.claims>result.claims) {
            cerr<<"diagnosis: inspect inference/claim "<<result.claims+1
                <<" and preceding declarations, or checker resource limits\n";
        } else if (result.required) {
            cerr<<"diagnosis: check the exact declaration equations and C/D claim order\n";
        } else if (trace.propose().front()!=rows.front()) {
            cerr<<"diagnosis: last claim differs from task goal\n";
        } else {
            cerr<<"diagnosis: check the final records and checker resource limits\n";
        }
    } catch (const std::exception &e) {
        cerr<<"diagnosis near line "<<trace.line<<": "<<e.what()<<"\n";
    }
}

static int check(const char *path,const Rows &rows,const Review &review,bool huge,bool partial) {
    std::vector<const char *> absent;
    if (!partial) {
        review.strict();
        for (auto &s:review.axiom_only) {
            require(s[0]=='c',"missing type pin in axiom");
            absent.push_back(s.c_str()+1);
        }
    }
    absent.push_back(nullptr);
    std::vector<struct vector> pins;
    for (size_t i=1;i<rows.size();i++) pins.push_back(descriptor(rows[i]));
    Mapping trace(path);
    file_result result{0,UINT64_MAX};
    int status=ht_file_check(reinterpret_cast<const uint8_t *>(trace.bytes.data()),
                             trace.bytes.size(),huge,descriptor(rows[0]),pins.data(),
                             pins.size(),absent.data(),&result);
    if (!status) {
        cout<<"accepted task with "<<pins.size()<<" declaration checks"
            <<(partial ? " (--allow-unpinned)" : "")<<"\n"
            <<"permitted axioms: eta, choice, infinity\ngoal ";
        std::map<string,size_t> arity;
        Formula(rows[0],arity).print(cout);
    } else if (status==100 && result.required!=UINT64_MAX) {
        diagnose(trace.bytes,rows,review,result);
    }
    return status;
}

static int run(int argc,char **argv) {
    View action=argc>1 ? argv[1] : "";
    bool infix=argc==4 && View(argv[2])=="--infix";
    if (action=="show" && (argc==3 || infix)) {
        Rows rows=load(argv[argc-1]);
        if (infix) cout<<"Reading aid only. Types are omitted and notation follows spelling. "
                       "Use show without --infix for the exact task.\n";
        Review review(rows,infix ? Display::infix : Display::exact);
        cout<<review.labels.size()<<" pins, "<<review.missing.size()
            <<" unpinned goal or declaration dependencies, "<<review.axiom_only.size()
            <<" unpinned axiom-only dependencies\n";
        return 0;
    }
    bool names=argc==6 && View(argv[2])=="--type-names";
    if (action=="propose" && (argc==5 || names) && View(argv[argc-2])=="-o") {
        Mapping input(argv[argc-3]);
        Trace trace(input.bytes);
        try { trace.read(); }
        catch (const std::invalid_argument &e) {
            throw std::invalid_argument("line "+std::to_string(trace.line)+": "+e.what());
        }
        Rows rows=trace.propose();
        Review review(rows);
        review.strict();
        save(argv[argc-1],rows);
        cout<<"proposed "<<rows.size()-1<<" pins from "<<trace.claims
            <<" claims. Review the task with show before checking. No proof checked.\n";
        if (names) trace.print_type_names(cout);
        return 0;
    }
    if (action=="check") {
        const char *task=nullptr,*input=nullptr;
        bool partial=false,huge=false;
        for (int i=2;i<argc;i++) {
            View a=argv[i];
            if (a=="--task" && !task && i+1<argc) task=argv[++i];
            else if (a=="--allow-unpinned") partial=true;
            else if (a=="--huge-pages") huge=true;
            else if (!input && a.size() && a[0]!='-') input=argv[i];
            else throw std::invalid_argument("unexpected argument");
        }
        if (task && input) {
            Rows rows=load(task);
            Review review(rows);
            return check(input,rows,review,huge,partial);
        }
    }
    cerr<<"usage: "<<argv[0]<<" propose [--type-names] INPUT.50 -o NEW.task\n"
        <<"       "<<argv[0]<<" show [--infix] FILE.task\n"
        <<"       "<<argv[0]<<" check --task FILE.task [--huge-pages] [--allow-unpinned] INPUT.50\n";
    return 2;
}
} // namespace task

int main(int argc,char **argv) {
    try {
        int status=task::run(argc,argv);
        return std::cout.flush() ? status : 111;
    } catch (const std::invalid_argument &e) {
        std::cerr<<"holtrace-task: "<<e.what()<<"\n";
        return 2;
    } catch (const std::exception &e) {
        std::cerr<<"holtrace-task: "<<e.what()<<"\n";
        return 111;
    }
}
