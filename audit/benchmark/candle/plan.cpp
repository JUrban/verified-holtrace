// Plan temporary abbreviations for the decision diagrams in the two
// machine certificates. Only for these prechecked, hash-pinned traces.
// The plan contains term slots and claim lines, never proof objects.
#include "../tracefile.hpp"
#include <algorithm>
#include <string>
#include <vector>

using Size = unsigned __int128;
static Size sum(Size a, Size b) {
    check(a+b >= a);
    return a+b;
}
static std::string decimal(Size n) {
    std::string s;
    do { s += char('0' + n%10); n /= 10; } while (n);
    std::reverse(s.begin(),s.end());
    return s;
}

template<class Visit>
static void records(const File &f, Visit visit) {
    check(!memcmp(f.data,"HOLTrace 1\n",11));
    line=1;
    for (const char *p=f.data+11; p<f.data+f.size; p=endp+1) {
        endp=(const char*)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && ++line < none);
        cur=p+1;
        visit(*p);
    }
}

struct Window {
    Id first=none, last=0, peak_line=0;
    Size peak=0;
};
static Window measure(const File &f) {
    // Count repeated edges at their full cost, without expanding the DAG.
    Window w;
    std::vector<Size> sizes;
    Id types=0;
    records(f,[&](char tag) {
        if (tag=='a' || tag=='b') ++types;
        if (tag=='c' || tag=='d') sizes.push_back(1);
        if (tag=='e' || tag=='f') {
            index_arg(types);
            Size a=sizes[index_arg(sizes.size())];
            Size b=sizes[index_arg(sizes.size())];
            sizes.push_back(sum(sum(a,b),1));
        }
        if (tag=='t') {
            Size n=0;
            while (cur<endp) n=sum(n,sizes[index_arg(sizes.size())]);
            if (n>=10000000) {
                w.first=std::min(w.first,line);
                w.last=line;
            }
            if (n>w.peak) { w.peak=n; w.peak_line=line; }
        }
    });
    check(w.first>100000 && w.last>=w.first && w.last<none-100000);
    return w;
}

struct Term {
    Id left, weight;
    bool cond, marked;
};
int main(int argc,char **argv) {
    check(argc==2);
    File f(argv[1]);
    for (Id i=0;i<10;i++) shortcut[(unsigned char)"!@#$%^&*()"[i]]=i+1;
    Window w=measure(f);
    std::vector<Term> terms;
    std::vector<bool> proofs;
    std::vector<Id> cuts, exits;
    Id first=none, last=0, count=0, types=0;
    char op=0;
    bool marked=false;
    records(f,[&](char tag) {
        auto term=[&]() { return terms[index_arg(terms.size())]; };
        auto proof=[&]() -> bool { return proofs[index_arg(proofs.size())]; };
        switch (tag) {
        case 'a': case 'b': ++types; return;
        case 'c': case 'd':
            index_arg(types);
            if (tag=='d') check(cur!=endp && *cur!=' '); // fresh prefix
            terms.push_back({none,1,tag=='c' && endp-cur==4 && !memcmp(cur,"COND",4),false});
            return;
        case 'e': case 'f': {
            Id t=index_arg(types), a=index_arg(terms.size());
            Term l=terms[a], r=term();
            Id n=std::min<Id>(256,1+l.weight+r.weight);
            bool m=l.marked || r.marked;
            // Allow room for the first shared children and the final cancellations.
            if (tag=='e' && t==0 && line>=w.first-100000 && line<=w.last+100000 &&
                n==256 && l.left!=none && terms[l.left].left!=none &&
                terms[terms[l.left].left].cond) {
                cuts.push_back(terms.size());
                m=true;
                n=1;
            }
            check(!m || tag=='e');
            terms.push_back({a,n,false,m});
            return;
        }
        case 't': {
            check(op);
            bool used=false;
            while (cur<endp) used=term().marked || used;
            if (used) {
                first=std::min(first,line);
                last=line;
                ++count;
            } else if (marked) {
                check(op=='V');
                exits.push_back(line);
            }
            proofs.push_back(used);
            op=0;
            return;
        }
        case '/': check(!proof()); return;
        }
        check(!op || !marked); // e.g. a definition with an unused equation
        op=tag;
        marked=false;
        switch (op) {
        case 'P': case 'E': case 'V': case 'Z':
            marked=proof(); marked=proof() || marked; break;
        case 'R': marked=term().marked; break;
        case 'S':
            check(!proof()); // ordinary template, possibly abbreviated arguments
            while (cur<endp) {
                check(!term().marked);
                marked=term().marked || marked;
            }
            break;
        case 'F': check(!term().marked && !proof()); break;
        case 'T': check(!proof()); break;
        case 'X': case 'C': case 'U': case 'B': check(!term().marked); break;
        case 'A': index_arg(types); check(!term().marked && !proof()); break;
        case 'D': break;
        default: check(false);
        }
    });
    check(!op && !cuts.empty() && exits.size()==2 && first<exits[0] && last<exits[1]);
    printf("%u\n%u\n%u\n%zu\n",first,exits[0],exits[1],cuts.size());
    for (Id id:cuts) printf("%u\n",id);
    fprintf(stderr,"{\"max_expanded_claim_nodes\":%s,\"peak_line\":%u,"
            "\"abbreviated_claims\":%u,\"cuts\":%zu,\"first_line\":%u,"
            "\"exit_lines\":[%u,%u]}\n",decimal(w.peak).c_str(),w.peak_line,count,
            cuts.size(),first,exits[0],exits[1]);
}
