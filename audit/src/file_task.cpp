// Separate CLI for reviewable HTTASK01 tasks. No inference result or
// proposed target from the trace reader can make "check" succeed.
#include "task_call.hpp"

namespace task {
static constexpr View magic="HTTASK01";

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
            return check(Mapping(input).bytes,rows,review,huge,partial);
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
