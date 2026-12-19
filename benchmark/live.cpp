// Untrusted trace analysis. No annotations or state from this program
// are consumed by the checker. All indices on the wire start at zero.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

using Id = uint32_t;
constexpr Id none = UINT32_MAX;
struct Life {
    Id born, last, keep;
};
struct Term {
    Life life;
    Id left, right;
};
struct Theorem {
    Life life;
    Id start;
};
static Id line;
static void check(bool valid) {
    if (!valid) {
        fprintf(stderr, "unsupported record or range at line %u\n", line);
        exit(1);
    }
}

static const char *cur, *endp;
static Id shortcut[256];
static Id index_arg(Id count) {
    check(cur < endp);
    uint64_t n = shortcut[(unsigned char)*cur];
    bool relative = n != 0;
    if (relative) ++cur;
    else {
        if (*cur == '-') { relative = true; ++cur; }
        const char *start = cur;
        while (cur < endp) {
            unsigned char c = *cur;
            if ('0' <= c && c <= '9') n = 32*n + c-'0';
            else if ('A' <= c && c <= 'V') n = 32*n + c-'A'+10;
            else break;
            check(n < none);
            ++cur;
        }
        check(cur != start);
        if (cur < endp && *cur==' ') ++cur;
    }
    if (relative) {
        check(n && n <= count);
        n = count - n;
    }
    check(n < count);
    return n;
}

static std::vector<Term> terms;
static std::vector<Theorem> theorems;
static std::vector<Id> roots, operands, premises;
static Id types, subsets, definitions, axioms, commands;
static char pending;
static Id use_term() {
    Id id = index_arg(terms.size());
    terms[id].life.last = line;
    return id;
}
static Id use_theorem() {
    Id id = index_arg(theorems.size());
    theorems[id].life.last = line;
    return id;
}
static void hold(Life &slot, Id until) {
    slot.keep = std::max(slot.keep, until);
}

static void record(char tag) {
    Life born{line, line, line};
    switch (tag) {
    case 'a': case 'b':
        ++types;
        return;
    case 'c': case 'd':
        index_arg(types);
        check(cur < endp);
        terms.push_back({born, none, none});
        return;
    case 'e': case 'f': {
        index_arg(types);
        Id l = use_term(), r = use_term();
        terms.push_back({born, l, r});
        break;
    }
    case '/':
        use_theorem();
        check(cur < endp);
        return;
    case 't':
        check(pending && cur != endp);
        for (Id i : operands) hold(terms[i].life, line);
        for (Id i : premises) hold(theorems[i].life, line);
        pending = 0;
        theorems.push_back({born, Id(roots.size())});
        while (cur != endp) {
            check(roots.size() < INT32_MAX);
            roots.push_back(use_term());
        }
        break;
    default:
        check(!pending || pending=='C');
        pending = tag;
        ++commands;
        operands.clear();
        premises.clear();
        switch (tag) {
        case 'X': ++axioms; [[fallthrough]];
        case 'B': case 'R': case 'U':
            operands.push_back(use_term());
            break;
        case 'E': case 'P': case 'V': case 'Z':
            premises.push_back(use_theorem());
            premises.push_back(use_theorem());
            break;
        case 'F':
            operands.push_back(use_term());
            premises.push_back(use_theorem());
            break;
        case 'S': case 'T':
            premises.push_back(use_theorem());
            while (cur != endp) {
                if (tag=='S') operands.push_back(use_term());
                else index_arg(types);
            }
            break;
        case 'C':
            ++definitions;
            hold(terms[use_term()].life, none);
            check(cur < endp);
            return;
        case 'A':
            ++subsets;
            index_arg(types);
            hold(terms[use_term()].life, none);
            use_theorem();  // the witness is checked immediately
            check(cur < endp && *cur==']');
            return;
        case 'D':
            index_arg(subsets);
            break;
        default: check(false);
        }
    }
    check(cur == endp);
}

// Closed intervals count old inputs and the new result together.
// Sweep the event differences in record order, with a final EOF event.
static std::vector<int32_t> delta;
static void interval(const Life &slot, Id end, Id weight=1) {
    check(slot.born <= end && end <= line);
    delta[slot.born] += weight;
    delta[end+1] -= weight;
}
static void sweep(const char *what, size_t total) {
    int64_t live=0, peak=0;
    Id where=0;
    for (Id i=1;i<=line;i++) {
        live += delta[i];
        if (live > peak) { peak=live; where=i; }
        check(live>=0);
    }
    check(live + delta[line+1] == 0 && peak <= int64_t(total));
    printf(",\n  \"%s\": {\"total\": %zu, \"peak\": %lld, \"line\": %u, \"eof\": %lld}",
           what, total, (long long)peak, where, (long long)live);
    std::fill(delta.begin(), delta.end(), 0);
}

// Experimental named-key table. Give each wire declaration a physical
// slot whose previous owner has expired before this declaration. The
// backing graph and its logical IDs are never overwritten by the probe.
static void assignments(const char *path) {
    for (const auto &t : terms) delta[t.life.born] = 1;
    for (Id i=1;i<=line;i++) delta[i] += delta[i-1];
    // delta[last] is the first zero-based insertion after the last use.
    // The dependency graph has been consumed. Reuse its two link fields.
    std::vector<Id> expired(terms.size()+1, none);
    for (Id i=0;i<terms.size();++i) {
        auto &t = terms[i];
        Id when = delta[t.life.keep];
        check(i < when && when <= terms.size());
        t.left = expired[when];
        expired[when] = i;
    }
    Id free=none, slots=0;
    for (Id i=0;i<terms.size();++i) {
        for (Id j=expired[i];j!=none;) {
            Id next=terms[j].left;
            terms[j].left=free;
            free=j;
            j=next;
        }
        if (free==none) terms[i].right=++slots;
        else {
            terms[i].right=terms[free].right;
            free=terms[free].left;
        }
    }
    FILE *f=fopen(path,"wb");
    check(f && fwrite(&slots,sizeof slots,1,f)==1);
    for (const auto &t : terms) check(fwrite(&t.right,sizeof t.right,1,f)==1);
    check(!fclose(f));
    fprintf(stderr,"reusable key slots: %u\n",slots);
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) return 2;
    int fd = open(argv[1],O_RDONLY);
    struct stat st;
    check(fd >= 0 && !fstat(fd,&st) && st.st_size >= 11);
    size_t size = st.st_size;
    const char *data = (const char *)mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
    check(data!=MAP_FAILED && !close(fd));
    check(!memcmp(data,"HOLTrace 1\n",11));
    const char *shorts = "!@#$%^&*()";
    for (Id i=0;i<10;i++) shortcut[(unsigned char)shorts[i]]=i+1;
    terms.reserve(size/16);
    theorems.reserve(size/32);
    roots.reserve(size/16);
    line=1;
    for (const char *p=data+11;p<data+size;p=endp+1) {
        check(++line < INT32_MAX-1);
        endp = (const char *)memchr(p,'\n',data+size-p);
        check(endp && endp!=p);
        cur=p+1;
        record(*p);
    }
    check(!pending && !theorems.empty());
    check(!munmap((void *)data,size));
    printf("{\n  \"bytes\": %zu, \"lines\": %u, \"types\": %u, \"instructions\": %u,"
           "\n  \"constants\": %u, \"subsets\": %u, \"axioms\": %u", size,line,types,commands,
           definitions,subsets,axioms);
    ++line;
    delta.resize(size_t(line)+2);
    hold(theorems.back().life,line);
    for (const auto &t : terms) interval(t.life,t.life.last);
    sweep("term_slots",terms.size());
    for (auto &t : theorems) {
        hold(t.life,t.life.last);
        interval(t.life,t.life.last);
    }
    sweep("theorem_slots",theorems.size());
    for (const auto &t : theorems) interval(t.life,t.life.keep);
    sweep("theorems",theorems.size());
    Id stop=roots.size();
    for (auto it=theorems.rbegin();it!=theorems.rend();++it) {
        interval(it->life,it->life.keep,stop-it->start);
        for (Id i=it->start;i<stop;i++) hold(terms[roots[i]].life,it->life.keep);
        stop=it->start;
    }
    sweep("sequent_cells",roots.size());
    // Children precede their parents. One reverse pass propagates the
    // maximum lifetime of all paths through shared ancestors.
    for (auto it=terms.rbegin();it!=terms.rend();++it) {
        Life &l=it->life;
        if (l.keep==none) l.keep=line;
        hold(l,l.last);
        interval(l,l.keep);
        if (it->left!=none) {
            hold(terms[it->left].life,l.keep);
            hold(terms[it->right].life,l.keep);
        }
    }
    sweep("term_nodes",terms.size());
    if (argc==3) assignments(argv[2]);
    puts("\n}");
}
