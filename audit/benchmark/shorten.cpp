// Untrusted producer. Replace any ordinary proof of |- x = x by R x.
// Write the replacement just before t so all term slots already exist.
// The output must go through the ordinary checker with its original task.
#include "wire.hpp"
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

constexpr Id eq = UINT32_MAX-1;
struct Node { Id fn, arg; };

static void emit(const char *p, const char *q) {
    check(q >= p && fwrite(p,1,q-p,stdout) == size_t(q-p));
}

static void reflexivity(Id x, Id count) {
    static const char digits[] = "0123456789ABCDEFGHIJKLMNOPQRSTUV";
    Id d = count-x;
    check(d);
    char b[16], *q=b+sizeof b, *p=q;
    *--p='\n';
    if (d<=10) *--p="!@#$%^&*()"[d-1];
    else {
        const bool relative = 32ull*d<=x;
        Id n=relative?d:x;
        do { *--p=digits[n%32]; n/=32; } while(n);
        if (relative) *--p='-';
    }
    *--p='R';
    emit(p,q);
}

int main(int argc, char **argv) {
    if (argc!=2) return 2;
    int fd=open(argv[1],O_RDONLY);
    struct stat st;
    check(fd>=0 && !fstat(fd,&st) && st.st_size>=11);
    size_t size=st.st_size;
    const char *data=(const char *)mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
    check(data!=MAP_FAILED && !close(fd));
    check(!memcmp(data,"HOLTrace 1\n",11));
    const char *shorts="!@#$%^&*()";
    for (Id i=0;i<10;i++) shortcut[(unsigned char)shorts[i]]=i+1;
    std::vector<Node> terms;
    std::vector<unsigned char> rule;
    terms.reserve(size/16);
    rule.reserve(size/32);
    Id types=0, stats[256]={}, replace[256]={}, left=0, right=0;
    const char *pending=nullptr, *after=nullptr, *start=data;
    line=1;
    Id ev=0, vv=0, pp=0, total=0;
    for (const char *p=data+11;p<data+size;p=endp+1) {
        check(++line < INT32_MAX && terms.size()<eq && rule.size()<eq);
        endp=(const char *)memchr(p,'\n',data+size-p);
        check(endp && endp!=p);
        cur=p+1;
        switch (*p) {
        case 'a': case 'b':
            ++types;
            break;
        case 'c': case 'd':
            index_arg(types);
            terms.push_back({*p=='c' && endp-cur==1 && *cur=='=' ? eq : none,none});
            break;
        case 'e': {
            index_arg(types);
            Id f=index_arg(terms.size()), x=index_arg(terms.size());
            terms.push_back({f,x});
            break;
        }
        case 'f':
            terms.push_back({none,none});
            break;
        case '/':
            break;
        case 't': {
            check(pending);
            unsigned char tag=*pending;
            ++stats[tag];
            if (tag=='E' && rule[left]=='R' && rule[right]=='R') ++ev;
            if (tag=='V' && (rule[left]=='R' || rule[right]=='R')) ++vv;
            if (tag=='P' && rule[left]=='R') ++pp;
            Id id=index_arg(terms.size());
            if (cur==endp && strchr("BUEPVZFST",tag)) {
                Node outer=terms[id];
                if (outer.fn<terms.size()) {
                    Node inner=terms[outer.fn];
                    if (inner.arg==outer.arg && inner.fn<terms.size() &&
                        terms[inner.fn].fn==eq) {
                        ++replace[tag];
                        ++total;
                        emit(start,pending);
                        emit(after,p);
                        reflexivity(outer.arg,terms.size());
                        start=p;
                    }
                }
            }
            rule.push_back(tag);
            pending=nullptr;
            break;
        }
        default:
            check(strchr("XRBUFPVZESTCAD",*p) && *p && (!pending || *pending=='C'));
            pending=p;
            after=endp+1;
            if (strchr("EVP",*p)) {
                left=index_arg(rule.size());
                right=index_arg(rule.size());
            }
        }
    }
    check(!pending);
    emit(start,data+size);
    check(!fflush(stdout));
    fprintf(stderr,"{\"bytes\":%zu,\"terms\":%zu,\"claims\":%zu,"
            "\"both_refl_E\":%u,\"either_refl_V\":%u,\"left_refl_P\":%u,"
            "\"replacements\":%u,\"rules\":{",size,terms.size(),rule.size(),ev,vv,pp,total);
    bool first=true;
    for (int i=0;i<256;i++) if (stats[i]) {
        fprintf(stderr,"%s\"%c\":[%u,%u]",first?"":",",i,stats[i],replace[i]);
        first=false;
    }
    fprintf(stderr,"}}\n");
}
