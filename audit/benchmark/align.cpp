// Optional, untrusted scheduling pass for native traces with distinct terms.
// Keep real variables off the projection marker bit. Unused variables are
// ordinary term declarations. No theorem, type or extension is added.
#include "tracefile.hpp"
#include <vector>

static PackedOutput w{stdout};
static Id types, terms, claims, pads, conflicts, variables;
static std::vector<Id> slot;

static void term() {
    Id i=index_arg(slot.size());
    w.arg(slot[i],terms);
}
// Reserve eight equally spaced bits for constants in the partition
// experiment. All non-padding variables then avoid both the marker
// and every constant bit. IDs start at 1 in the machine dictionary.
static void variable(bool pad, bool partition, bool constant) {
    ++variables;
    auto conflict=[&]() {
        Id bit=(terms+1)%32;
        return bit==15 || (partition && ((bit%4==0)!=constant));
    };
    if (!conflict()) return;
    ++conflicts;
    if (!pad) return;
    do {
        check(types && terms<INT32_MAX-1);
        if (partition && types>=32) {
            // Share a name among distinct types to reduce string traffic.
            fprintf(w.out,"d%c htPad%u\n","0123456789ABCDEFGHIJKLMNOPQRSTUV"[pads%32],pads/32);
        } else if (partition) {
            fprintf(w.out,"d0 htPadEarly%u\n",pads);
        } else {
            fprintf(w.out,"d0 htPad%u\n",pads);
        }
        ++terms;
        ++pads;
    } while (conflict());
}

int main(int argc, char **argv) {
    bool opaque=false, pack=false, partition=false;
    if (argc<2) return 2;
    for (int i=2;i<argc;++i) {
        if (!strcmp(argv[i],"--opaque")) opaque=true;
        else if (!strcmp(argv[i],"--partition")) partition=opaque=true;
        else if (!strcmp(argv[i],"--pack-only")) pack=true;
        else return 2;
    }
    File f(argv[1]);
    check(!memcmp(f.data,"HOLTrace 1\n",11));
    w.bytes(f.data,f.data+11);
    for (Id i=0;i<10;i++) shortcut[(unsigned char)"!@#$%^&*()"[i]]=i+1;
    slot.reserve(f.size/16);
    line=1;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        check(++line<INT32_MAX && terms<INT32_MAX && claims<INT32_MAX && types<INT32_MAX);
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && *p);
        cur=p+1;
        if (*p=='d' || (opaque && *p=='c')) variable(!pack,partition,*p=='c');
        if (strchr("abcdDEPTVZ/",*p)) {
            if (*p=='a' || *p=='b') ++types;
            if (*p=='c' || *p=='d') {
                index_arg(types);
                if (!pack && *p=='d') check(endp-cur<5 || memcmp(cur,"htPad",5));
                slot.push_back(terms++);
            }
            w.bytes(p,endp+1);
            continue;
        }
        putc(*p,w.out);
        w.last=false;
        switch (*p) {
        case 'e': case 'f':
            w.arg(index_arg(types),types);
            term(); term();
            slot.push_back(terms++);
            break;
        case 'A':
            w.arg(index_arg(types),types);
            term(); w.arg(index_arg(claims),claims);
            check(cur<endp && *cur==']');
            w.suffix(cur,endp);
            cur=endp;
            break;
        case 'S':
            w.arg(index_arg(claims),claims);
            while (cur<endp) { term(); term(); }
            break;
        case 't':
            do { term(); } while (cur<endp);
            ++claims;
            break;
        case 'C':
            term();
            check(cur<endp);
            w.suffix(cur,endp);
            cur=endp;
            break;
        case 'F': term(); w.arg(index_arg(claims),claims); break;
        case 'R': case 'X': case 'U': case 'B': term(); break;
        default: check(false);
        }
        check(cur==endp);
        putc('\n',w.out);
    }
    check(!fflush(w.out) && !ferror(w.out));
    fprintf(stderr,"{\"variables\":%u,\"conflicts\":%u,\"pads\":%u,\"terms\":%u,\"claims\":%u}\n",
            variables,conflicts,pads,terms,claims);
}
