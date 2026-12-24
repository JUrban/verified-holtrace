// Analyze an already accepted trace. The dump is advisory. No part of it
// (including the sharing suggestions) is an input to the trusted checker.
#include "wire.hpp"
#include <algorithm>
#include "tracefile.hpp"
#include <vector>

struct Proof { Id left=none, right=none; };
static std::vector<Proof> proofs;
static std::vector<bool> exported;
static std::vector<unsigned char> rule, uses;
static std::vector<Id> start, cells, witnesses;
static Id types, terms;

static Id premise() {
    Id i=index_arg(proofs.size());
    if (uses[i]<2) ++uses[i]; // distinguish zero, one and several
    return i;
}

static void read_trace(const char *path) {
    File f(path);
    check(!memcmp(f.data,"HOLTrace 1\n",11));
    const char *shorts="!@#$%^&*()";
    for (Id i=0;i<10;i++) shortcut[(unsigned char)shorts[i]]=i+1;
    proofs.reserve(f.size/32);
    cells.reserve(f.size/16);
    rule.reserve(f.size/32);
    uses.reserve(f.size/32);
    start.reserve(f.size/32);
    start.push_back(0);
    line=1;
    char tag=0;
    Proof current;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        check(++line<INT32_MAX && proofs.size()<none && cells.size()<none);
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && *p);
        cur=p+1;
        switch (*p) {
        case 'a': case 'b': ++types; break;
        case 'c': case 'd': case 'e': case 'f': ++terms; break;
        case '/': exported[premise()]=true; break;
        case 't':
            check(tag && cur<endp);
            while (cur<endp) cells.push_back(index_arg(terms));
            start.push_back(cells.size());
            proofs.push_back(current);
            uses.push_back(0);
            exported.push_back(false);
            rule.push_back(tag);
            tag=0;
            break;
        default:
            check(!tag || tag=='C');
            tag=*p;
            current=Proof{};
            switch(tag) {
            case 'A': index_arg(types); index_arg(terms); witnesses.push_back(premise()); break;
            case 'F': index_arg(terms); current.left=premise(); break;
            case 'S': case 'T': current.left=premise(); break;
            case 'E': case 'P': case 'V': case 'Z':
                current.left=premise(); current.right=premise(); break;
            default: check(strchr("XRBUCD",tag));
            }
        }
    }
    check(!tag && proofs.size());
    printf("{\"bytes\":%zu,\"terms\":%u,\"types\":%u,\"claims\":%zu,\"cells\":%zu",
           f.size,terms,types,proofs.size(),cells.size());
}

// An edge is eligible if both instructions belong to this family and
// the earlier result has just this one consumer, including export uses.
// Each component of eligible edges is a tree directed towards its root.
static void chains(const char *tags) {
    bool in[256]={};
    for (const char *q=tags;*q;q++) in[(unsigned char)*q]=true;
    std::vector<Id> count(proofs.size(),1);
    Id members=0, edges=0, largest=0, roots=0, beta=0;
    std::vector<bool> has_beta(proofs.size());
    for (Id i=0;i<proofs.size();++i) if (in[rule[i]]) {
        ++members;
        has_beta[i]=rule[i]=='B';
        for (Id j:{proofs[i].left,proofs[i].right}) {
            if (j==none || !in[rule[j]] || uses[j]!=1) continue;
            count[i]+=count[j];
            has_beta[i]=has_beta[i] || has_beta[j];
            count[j]=0;
            ++edges;
        }
    }
    for (Id i=0;i<count.size();++i) if (count[i]>1) {
        ++roots;
        if (has_beta[i]) beta+=count[i];
        largest=std::max(largest,count[i]);
    }
    printf(",\"%s\":{\"members\":%u,\"edges\":%u,\"in_chains\":%u,"
           "\"with_beta\":%u,\"components\":%u,\"largest\":%u}",
           tags,members,edges,edges+roots,beta,roots,largest);
}

static uint64_t mix(uint64_t x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}

// Split all comparisons into separate passes so a hash collision always
// receives an exact length and cell comparison under the chosen relation.
static void sharing(const char *key, bool ordered, const char *dest=nullptr) {
    size_t capacity=1;
    while (capacity<rule.size()*3/2) capacity*=2;
    std::vector<Id> slots(capacity,none), reps;
    Id duplicates=0, closed=0;
    if (dest) reps.reserve(rule.size());
    for (Id i=0;i<rule.size();++i) {
        Id a=start[i], b=start[i+1];
        if (!ordered && b-a>2) std::sort(cells.begin()+a,cells.begin()+b-1);
        uint64_t h=0;
        for (Id k=a;k<b;++k) h=mix(h+cells[k]+1);
        size_t pos=h&(capacity-1);
        while (slots[pos]!=none) {
            Id j=slots[pos];
            if (start[j+1]-start[j]==b-a &&
                !memcmp(&cells[start[j]],&cells[a],(b-a)*sizeof(Id))) break;
            pos=(pos+1)&(capacity-1);
        }
        if (slots[pos]==none) slots[pos]=i;
        else { ++duplicates; if (b-a==1) ++closed; }
        if (dest) reps.push_back(slots[pos]);
    }
    printf(",\"%s\":{\"duplicates\":%u,\"closed\":%u}",key,duplicates,closed);
    if (dest) {
        FILE *f=fopen(dest,"wb");
        check(f && fwrite(reps.data(),sizeof(Id),reps.size(),f)==reps.size());
        check(!fclose(f));
    }
}

static void archive(const char *path, const char *dest) {
    File file(path);
    check(file.size==40+4ull*types+8ull*terms);
    auto h=(const uint64_t*)file.data;
    check(h[0]==types && h[1]==terms && h[2]<none && h[3]<none && h[4]<none);
    auto ids=(const Id*)(file.data+40);
    auto tm=ids+types;
    std::vector<bool> seen(h[2]+1);
    Id dt=0, dm=0, da=0;
    for (Id i=0;i<types;i++) {
        check(ids[i] && ids[i]<=h[2]);
        dt+=!seen[ids[i]];
        seen[ids[i]]=true;
    }
    std::vector<Id> project(h[3]+1);
    seen.assign(h[4]+1,false);
    for (Id i=0;i<terms;i++) {
        Id n=tm[2ull*i], p=tm[2ull*i+1]&0x7fffffffu;
        check(n && n<=h[3] && p && p<=h[4]);
        check(!project[n] || project[n]==p);
        dm+=!project[n];
        project[n]=p;
        da+=!seen[p];
        seen[p]=true;
    }
    printf(",\"distinct_types\":%u,\"distinct_named\":%u,\"distinct_projected\":%u",dt,dm,da);
    for (Id &x:cells) x=tm[2ull*x];
    sharing("ordered_named",true);
    sharing("set_named",false);
    for (Id &x:cells) x=project[x];
    sharing("set_alpha",false,dest);
}

#include "footprint.hpp"
#include "subsume.hpp"
#include "instances.hpp"
#include "poly.hpp"

// Assign earlier claims to the cut roots that need them. Every export,
// definition, witness and axiom remains live. Only ordinary proof edges
// can be bypassed. The top bit records a use outside the selected proofs.
static void cones(const char *file) {
    FILE *f=fopen(file,"r");
    check(f);
    std::vector<Id> roots;
    Id id;
    while (fscanf(f,"%u",&id)==1) {
        check(roots.size()<63 && id<proofs.size() &&
              (roots.empty() || roots.back()<id) && !strchr("XCDA",rule[id]));
        roots.push_back(id);
    }
    check(!roots.empty() && feof(f) && !fclose(f));
    constexpr uint64_t outside=UINT64_C(1)<<63;
    std::vector<uint64_t> owner(proofs.size());
    for (Id i:witnesses) owner[i]=outside;
    std::vector<Id> private_count(roots.size());
    Id shared=0, unused=0, n=roots.size();
    for (Id i=proofs.size();i--;) {
        uint64_t flags=owner[i];
        if (exported[i] || strchr("XCDA",rule[i])) flags|=outside;
        if (n && roots[n-1]==i) {
            check(flags&outside);
            flags=UINT64_C(1)<<(--n);
        }
        if (!flags) { ++unused; continue; }
        if (!(flags&outside)) {
            if (flags&(flags-1)) ++shared;
            else ++private_count[__builtin_ctzll(flags)];
        }
        for (Id j:{proofs[i].left,proofs[i].right})
            if (j!=none) owner[j]|=flags;
    }
    check(!n);
    printf(",\"unused\":%u,\"shared\":%u,\"private\":[",unused,shared);
    for (Id i=0;i<roots.size();++i)
        printf("%s%u",i?",":"",private_count[i]);
    puts("]}");
    check(!fflush(stdout));
}

int main(int argc, char **argv) {
    bool examine=argc==3 && !strcmp(argv[2],"--footprint");
    bool encode=argc==5 && !strcmp(argv[2],"--implicit");
    if (argc!=2 && argc!=4 && !examine && !encode) return 2;
    read_trace(argv[1]);
    if (argc==4 && !strcmp(argv[2],"--cones")) {
        cones(argv[3]);
        return 0;
    }
    if (argc==4 && (!strcmp(argv[2],"--instances") || !strcmp(argv[2],"--closed") ||
                    !strcmp(argv[2],"--lambda"))) {
        instances::write(argv[1],argv[3],!strcmp(argv[2],"--closed"),!strcmp(argv[2],"--lambda"));
        puts("}");
        check(!fflush(stdout));
        return 0;
    }
    if (argc==4 && (!strcmp(argv[2],"--poly") || !strcmp(argv[2],"--atoms") || !strcmp(argv[2],"--data"))) {
        poly::write(argv[1],argv[3],argv[2]);
        puts("}");
        check(!fflush(stdout));
        return 0;
    }
    if (argc==4 && !strcmp(argv[2],"--subsume")) {
        subsume::write(argv[1],argv[3]);
        puts("}");
        check(!fflush(stdout));
        return 0;
    }
    // Lowercase s is INST applied directly to a BETA result.
    for (Id i=0;i<proofs.size();i++)
        if (rule[i]=='S' && rule[proofs[i].left]=='B') rule[i]='s';
    for (const char *family: {"E","EF","V","Bs","BsV","EFVBs","EFVBsP","STs"})
        chains(family);
    if (examine || encode) footprint(argv[1],encode?argv[3]:nullptr,encode?argv[4]:nullptr);
    std::vector<Proof>().swap(proofs);
    std::vector<unsigned char>().swap(uses);
    if (argc==4) archive(argv[2],argv[3]);
    puts("}");
    check(!fflush(stdout));
}
