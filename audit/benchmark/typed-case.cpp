// Diagnostic for the pinned pruned Fermat input. Rebuild only the terms
// reachable from a T parent and its image, then call the same projection
// and matcher code as the checker. This is not a derivation check.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unordered_map>
#include <vector>

#define _Static_assert static_assert
extern "C" {
#include "../src/project.h"
uint64_t try_tmatch(const ht_record *,const ht_record *,const uint64_t *,
                    uint64_t,const ht_record *,uint64_t,uint64_t);
}
using std::string;
using std::vector;
using std::unordered_map;
using Key = uint64_t;
using Id = uint32_t;
constexpr Id mask = 0x7fffffff;
constexpr size_t parent = 3235235641, request = 3235235659, claim = 3235235669, end = 3235235690;

static Key pack(Key tag, Key a, Key b) {
    return tag<<62 | a<<31 | b;
}
struct Graph {
    vector<ht_record> nodes;
    unordered_map<Key,Id> ids;
    Id add(Key k) {
        auto &i=ids[k];
        if (!i) {
            nodes.push_back({k,0});
            i=nodes.size();
        }
        return i;
    }
    Id arrow(Id a, Id b) { return add(pack(2,a,b)); }
    Key get(Id id) const { return nodes.at(id-1).key; }
};

static Graph types, terms;
static unordered_map<string,Id> names, stamps={{"ind",0}};
static vector<Id> tys, offsets, type_positions;
static unordered_map<Id,Id> named;
static const char *base;
static ht_projection proj;

static Id number(const char *&p, Id count) {
    const char *s="!@#$%^&*()", *t=strchr(s,*p);
    if (t) {
        ++p;
        return count-1-(t-s);
    }
    bool neg=*p=='-';
    p+=neg;
    Id n=0;
    while ((*p>='0' && *p<='9') || (*p>='A' && *p<='V')) {
        n=(n<<5)+(*p<='9' ? *p-'0' : *p-'A'+10);
        ++p;
    }
    p+=(*p==' ');
    return neg ? count-n : n;
}
static Id name(const string &s) {
    auto &i=names[s];
    if (!i) i=names.size();
    return i;
}

static Id application(const char *p, const char *q) {
    Id n=number(p,0);
    vector<Id> args;
    for (Id j=0;j<n;j++) args.push_back(tys.at(number(p,tys.size())));
    string s(p,q);
    if (s=="fun") return types.arrow(args.at(0),args.at(1));
    if (s=="bool") return 1;
    Id stamp=1, tail=1;
    for (Id j=0;j<stamps.at(s);j++) stamp=types.arrow(1,stamp);
    for (auto j=args.rbegin();j!=args.rend();++j) tail=types.arrow(*j,tail);
    return types.arrow(2,types.arrow(stamp,tail));
}

static Id term(Id i) {
    if (named.count(i)) return named.at(i);
    Id pos=offsets.at(i);
    auto p=base+pos;
    char c=*p++;
    // Relative type references use the type count at the original record.
    auto next=std::lower_bound(type_positions.begin(),type_positions.end(),pos);
    Id t=tys.at(number(p,next-type_positions.begin()));
    Key k;
    if (c=='e' || c=='f') {
        Id a=number(p,i), b=number(p,i);
        Id x=term(a), y=term(b);
        k=pack(c=='e'?2:3,x,y);
    } else {
        const char *q=static_cast<const char *>(memchr(p,10,base+end-p));
        assert(q);
        string s(p,q);
        if (c=='c' && (s=="=" || s=="@")) {
            Key typ=types.get(t);
            k=pack(1,s=="@",s=="=" ? (typ>>31)&mask : typ&mask);
        } else k=pack(0,name(c+s),t);
    }
    return named[i]=terms.add(k);
}

// Count unfolded occurrences without expanding the whole tree in memory.
static unordered_map<Id,Key> type_sizes, term_sizes;
static Key probes;
static Key type_size(Id i) {
    ++probes;
    if (type_sizes.count(i)) return type_sizes.at(i);
    Key k=types.get(i);
    return type_sizes[i]=1+((k>>62)==2 ? type_size((k>>31)&mask)+type_size(k&mask) : 0);
}
static Key visits(Id i) {
    ++probes;
    if (term_sizes.count(i)) return term_sizes.at(i);
    Key k=proj.pool.records[i-1].key;
    Id a=(k>>31)&mask, b=k&mask;
    switch (k>>62) {
    case 0: return term_sizes[i]=1+(a ? type_size(terms.get(a)&mask) : 0);
    case 1: return term_sizes[i]=1+type_size(b);
    case 2: return term_sizes[i]=1+visits(a)+visits(b);
    default: return term_sizes[i]=1+type_size(a)+visits(b);
    }
}

int main(int argc, char **argv) {
    assert(argc==2);
    int fd=open(argv[1],O_RDONLY);
    struct stat st;
    assert(fd>=0 && !fstat(fd,&st) && st.st_size==3915837298LL);
    base=static_cast<const char *>(mmap(nullptr,end,PROT_READ,MAP_PRIVATE,fd,0));
    assert(base!=MAP_FAILED && !memcmp(base+request,"T!73G-PNN\n",claim-request));
    offsets.reserve(177671927);
    vector<Id> goals;
    types.add(0);
    types.add(1);
    Key pairs[2]={};
    for (const char *p=base,*q; p<base+end; p=q+1) {
        q=static_cast<const char *>(memchr(p,10,base+end-p));
        assert(q);
        const char *r=p+1;
        if (*p=='a' || *p=='b') type_positions.push_back(p-base);
        if (*p=='a') tys.push_back(types.add(pack(1,name(string(r,q)),0)));
        if (*p=='A') {
            for (int i=0;i<3;i++) number(r,0);
            assert(*r==']');
            ++r;
            string s(r,strchr(r,']'));
            Id k=s=="prod" ? 1 : s=="num" ? 2 : stamps.size()+2;
            stamps[s]=k;
        }
        if (*p=='b') tys.push_back(application(r,q));
        if (*p>='c' && *p<='f') offsets.push_back(p-base);
        if (p==base+parent || p==base+claim)
            while (r<q) goals.push_back(number(r,offsets.size()));
        if (p==base+request) {
            assert(*r=='!');
            ++r;
            for (Key &x:pairs) x=tys.at(number(r,tys.size()));
            assert(r==q);
        }
    }
    assert(goals.size()==8 && tys.size()==489899 && offsets.size()==177671927);
    for (Id &i:goals) i=term(i);
    constexpr Id cap=0xfffff;
    proj={{new ht_record[cap](),0,cap,new Key[cap+1]()},new Id[cap+1](),new Id[cap+1](),
          0,terms.nodes.data(),1ULL<<40};
    assert(ht_project(&proj,terms.nodes.size()));
    for (int i=0;i<4;i++) {
        Id a=proj.cache[goals.at(i)], b=proj.cache[goals.at(i+4)];
        Key ok=try_tmatch(proj.pool.records,terms.nodes.data(),pairs,1,types.nodes.data(),a,b);
        // With a fixed substitution, a successful comparison can remember
        // the checked image for each source ID in each of the two domains.
        // Count root and child probes, including hits, on the source DAG.
        term_sizes.clear();
        type_sizes.clear();
        probes=0;
        Key unfolded=visits(a);
        printf("pair %d source visits %lu match %lu identical %d terms %zu types %zu probes %lu\n",
               i+1,unfolded,ok,a==b,term_sizes.size(),type_sizes.size(),probes);
        assert(ok==1 && probes<=unfolded);
        if (i==1) assert(a==b && unfolded==20389425);
    }
}
