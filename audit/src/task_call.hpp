// Shared file launchers for the published checker image.
#pragma once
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
#ifdef HT_TASK_LIMITS
    if (result.diagnosis[0]) {
        cerr<<"diagnosis: "<<result.diagnosis<<"\n";
        return;
    }
#endif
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

static int check(View trace,const Rows &rows,const Review &review,bool huge,bool partial,
                 bool announce=true,const Symbols &unconstrained={}) {
    std::vector<const char *> absent;
    if (!partial) {
        review.strict();
        for (auto &s:review.axiom_only) {
            require(s[0]=='c',"missing type pin in axiom");
            if (unconstrained.count(s)) continue;
            absent.push_back(s.c_str()+1);
        }
    }
    absent.push_back(nullptr);
    std::vector<struct vector> pins;
    for (size_t i=1;i<rows.size();i++) pins.push_back(descriptor(rows[i]));
    file_result result{};
    result.required=UINT64_MAX;
    int status=ht_file_check(reinterpret_cast<const uint8_t *>(trace.data()),
                             trace.size(),huge,descriptor(rows[0]),pins.data(),
                             pins.size(),absent.data(),&result);
    if (!status && announce) {
        cout<<"accepted task with "<<pins.size()<<" declaration checks"
            <<(partial ? " (--allow-unpinned)" : "")<<"\n"
            <<"permitted axioms: eta, choice, infinity\ngoal ";
        std::map<string,size_t> arity;
        Formula(rows[0],arity).print(cout);
    } else if (status==100 && result.required!=UINT64_MAX) {
        diagnose(trace,rows,review,result);
#if defined(HT_TASK_LIMITS) && !defined(HT_LONG_WALK)
        if (result.retry_large)
            cerr<<(announce ? "try make task-checker-large and build/holtrace-task-large"
                            : "try make goals-checker-large and build/check-large")
                <<" with the same arguments\n";
#endif
    }
    return status;
}

} // namespace task
