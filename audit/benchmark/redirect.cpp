// An untrusted producer redirects premises to earlier claims. Leave every
// t and declaration in place until the reference pruner follows the new
// dependency edges. No rewriting of A witnesses or exports.
#include "wire.hpp"
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

static bool digit(char c) {
    return ('0'<=c && c<='9') || ('A'<=c && c<='V');
}
static void emit(const char *p, const char *q) {
    check(q>=p && fwrite(p,1,q-p,stdout)==size_t(q-p));
}
static void use_earlier(Id id, Id thms, char before, char after) {
    char buf[16], *q=buf+sizeof buf, *p=q;
    Id diff=thms-id;
    check(diff);
    if (diff<=10) *--p="!@#$%^&*()"[diff-1];
    else {
        const bool relative=32ull*diff<=id;
        Id n=relative?diff:id;
        do { *--p="0123456789ABCDEFGHIJKLMNOPQRSTUV"[n%32]; n/=32; } while(n);
        if (relative) *--p='-';
    }
    if (digit(before) && digit(*p)) *--p=' ';
    emit(p,q);
    if (digit(q[-1]) && digit(after)) putchar(' ');
}

// Only EQ_MP and TRANS can consume a renamed conclusion while keeping
// the exact named result. Check the portions they retain in the output.
// Using wire slot equality here may miss matches when declarations repeat.
struct Children { Id f=none, x=none; };
static std::vector<Children> terms;
static std::vector<Id> offsets={0}, cells;
static Id select_rep(char tag, bool second, Id i, Id j) {
    if (i==j) return i;
    Id a=offsets[i], b=offsets[j], n=offsets[i+1]-a;
    if (n!=offsets[j+1]-b || memcmp(&cells[a],&cells[b],(n-1)*sizeof(Id))) return i;
    Id p=cells[a+n-1], q=cells[b+n-1];
    if (p==q || (tag=='P' && second)) return j;
    if (tag!='P' && tag!='V') return i;
    if (tag=='V' && !second) {
        p=terms[p].f;
        q=terms[q].f;
        if (p==none || q==none) return i;
    }
    return terms[p].x!=none && terms[p].x==terms[q].x ? j:i;
}

int main(int argc, char **argv) {
    bool unrestricted=argc==4 && !strcmp(argv[3],"--unrestricted");
    if (argc!=3 && !unrestricted) return 2;
    std::vector<Id> reps;
    FILE *f=fopen(argv[2],"rb");
    check(f && !fseek(f,0,SEEK_END));
    long len=ftell(f);
    check(len>0 && len%4==0 && len/4<none);
    rewind(f);
    reps.resize(len/4);
    check(fread(reps.data(),4,reps.size(),f)==reps.size() && !fclose(f));
    int fd=open(argv[1],O_RDONLY);
    struct stat st;
    check(fd>=0 && !fstat(fd,&st) && st.st_size>=11);
    size_t size=st.st_size;
    const char *data=(const char *)mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
    check(data!=MAP_FAILED && !close(fd));
    check(!memcmp(data,"HOLTrace 1\n",11));
    const char *shorts="!@#$%^&*()";
    for (Id i=0;i<10;i++) shortcut[(unsigned char)shorts[i]]=i+1;
    terms.reserve(size/16);
    offsets.reserve(reps.size()+1);
    cells.reserve(size/16);
    Id thms=0, types=0, references=0;
    line=1;
    const char *start=data;
    for (const char *p=data+11;p<data+size;p=endp+1) {
        check(++line<INT32_MAX);
        endp=(const char *)memchr(p,'\n',data+size-p);
        check(endp && endp!=p && *p);
        cur=p+1;
        if (*p=='t') {
            check(thms<reps.size() && reps[thms]<=thms);
            check(cur<endp);
            while (cur<endp) cells.push_back(index_arg(terms.size()));
            check(cells.size()<none);
            offsets.push_back(cells.size());
            ++thms;
            continue;
        }
        if (*p=='a' || *p=='b') {++types;continue;}
        if (strchr("cdef",*p)) {
            Children d;
            if (*p=='e') {
                index_arg(types);
                d.f=index_arg(terms.size());
                d.x=index_arg(terms.size());
            }
            terms.push_back(d);
            continue;
        }
        if (!strchr("FEVPZST",*p)) continue;
        if (*p=='F') index_arg(terms.size());
        const char *first=cur;
        Id i=index_arg(thms), j=none;
        if (strchr("EVPZ",*p)) j=index_arg(thms);
        Id u=unrestricted ? reps[i]:select_rep(*p,false,i,reps[i]);
        Id v=j==none ? none:unrestricted ? reps[j]:select_rep(*p,true,j,reps[j]);
        if (i==u && j==v) continue;
        references+=(i!=u)+(j!=v);
        if (first[-1]==' ') --first;
        emit(start,first);
        if (j==none) use_earlier(u,thms,first==p+1?0:first[-1],*cur);
        else {
            // Force a separator only when both sides use ordinary digits.
            Id n=v;
            bool absolute=thms-n>10 && 32ull*(thms-n)>n;
            use_earlier(u,thms,0,absolute?'0':0);
            use_earlier(n,thms,0,*cur);
        }
        start=cur;
    }
    check(thms==reps.size());
    emit(start,data+size);
    check(!fflush(stdout));
    fprintf(stderr,"{\"redirected\":%u}\n",references);
}
