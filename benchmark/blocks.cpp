// Move an implicit proof tree just before its one explicit consumer.
// Term declarations and all explicit claims retain their order. The
// scheduler fails if an implicit result would have to survive a block.
#include "tracefile.hpp"
#include <vector>
#include <algorithm>

struct Step {
    Id a=none, b=none;
    char tag=0;
    bool binary() const { return tag && strchr("EVPZ",tag); }
    Id left() const { return binary()?a:none; }
    Id right() const { return binary() || tag=='F'?b:none; }
};
static PackedOutput w{stdout};
static std::vector<Step> rows;
static Id issued, terms, types, implicit_count, longest;

static Step parse(char tag) {
    check(tag && strchr("EFVBPZUR",tag));
    Step s{none,none,tag};
    s.a=index_arg(s.binary()?rows.size():terms);
    if (s.binary() || tag=='F') s.b=index_arg(rows.size());
    check(cur==endp);
    return s;
}

static Id published(Id i) {
    check(i<rows.size() && !rows[i].tag && rows[i].a<issued);
    return rows[i].a;
}
static void emit(Step r, bool internal) {
    if (internal) putc('I',stdout);
    putc(r.tag,stdout);
    w.last=false;
    if (r.binary()) w.arg(published(r.a),issued);
    else w.arg(r.a,terms);
    if (r.b!=none) w.arg(published(r.b),issued);
    putc('\n',stdout);
}
static void discharge(Step root) {
    static std::vector<Id> todo, spent;
    auto schedule=[](Id i) {
        if (i!=none && rows.at(i).tag) todo.push_back(i);
    };
    schedule(root.right());
    schedule(root.left());
    while (!todo.empty()) {
        Id i=todo.back();
        Step r=rows[i];
        check(r.tag);
        size_t n=todo.size();
        schedule(r.right());
        schedule(r.left());
        if (n!=todo.size()) continue;
        emit(r,true);
        rows[i]={issued++,none,0};
        spent.push_back(i);
        todo.pop_back();
    }
    emit(root,false);
    for (Id i:spent) rows[i].a=none;
    longest=std::max(longest,Id(spent.size()));
    spent.clear();
}

int main(int argc, char **argv) {
    if (argc!=2) return 2;
    File f(argv[1]);
    constexpr char header[]="HOLTrace 1 implicit-1\n";
    size_t initial=sizeof(header)-1;
    check(f.size>=initial && !memcmp(f.data,header,initial));
    fputs(header,stdout);
    for (Id i=0;i<10;i++) shortcut[(unsigned char)"!@#$%^&*()"[i]]=i+1;
    rows.reserve(f.size/24);
    line=1;
    Step pending;
    for (const char *p=f.data+initial;p<f.data+f.size;p=endp+1) {
        check(++line<INT32_MAX && rows.size()<INT32_MAX && terms<INT32_MAX);
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && *p);
        cur=p+1;
        if (*p=='I') {
            check(cur<endp && !pending.tag);
            char tag=*cur++;
            rows.push_back(parse(tag));
            ++implicit_count;
            continue;
        }
        if (strchr("EFVBPZUR",*p)) {
            check(!pending.tag);
            pending=parse(*p);
            continue;
        }
        if (*p=='t') {
            if (pending.tag) discharge(pending);
            rows.push_back({issued++,none,0});
            pending=Step{};
        } else if (strchr("ab",*p)) ++types;
        else if (strchr("cdef",*p)) ++terms;
        else check(!pending.tag);
        if (strchr("AST/",*p)) {
            putc(*p,stdout);
            w.last=false;
            if (*p=='A') {
                w.arg(index_arg(types),types);
                w.arg(index_arg(terms),terms);
            }
            w.arg(published(index_arg(rows.size())),issued);
            w.suffix(cur,endp);
            putc('\n',stdout);
        } else {
            check(strchr("abcdeftCDX",*p));
            w.bytes(p,endp+1);
        }
    }
    check(issued==rows.size() && !pending.tag && !ferror(stdout) && !fflush(stdout));
    fprintf(stderr,"{\"claims\":%u,\"implicit\":%u,\"largest\":%u}\n",
            issued,implicit_count,longest);
}
