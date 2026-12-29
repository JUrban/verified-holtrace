#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>
typedef uint64_t slot;
typedef uint32_t key;
extern slot try_weave(slot *,slot *,slot *,slot *,slot *,slot *,slot *,key *,slot,slot);

static slot slots[13];
static key cache[13];
static const key keys[] = {0, 0x80000000u, UINT32_MAX, 1};
#define NONE (UINT64_MAX-1)

/* Enumerate all words of lengths zero through three over four keys.
   Use separate slot numbers on all three sides. */
static slot *sequence(unsigned code, slot *end, unsigned side, unsigned *set) {
    *set=0;
    while (code) {
        --code;
        *--end=side*4+(code&3);
        *set |= 1u<<(code&3);
        code >>= 2;
    }
    return end;
}

int main(void) {
    size_t page=sysconf(_SC_PAGESIZE);
    char *arena=mmap(0,6*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(arena != MAP_FAILED);
    for (unsigned i=1;i<6;i+=2) assert(!mprotect(arena+i*page,page,PROT_NONE));
    slot *le=(slot *)(arena+page), *re=(slot *)(arena+3*page), *qe=(slot *)(arena+5*page);
    for (unsigned i=0;i<12;++i) {
        slots[i]=((slot)(12-i)<<32)|0xdeadbeef;
        cache[12-i]=keys[i%4];
    }
    unsigned checks=0, accepted=0;
    for (unsigned i=0;i<85;++i) for (unsigned j=0;j<85;++j)
        for (unsigned k=0;k<85;++k) {
            unsigned a,b,c;
            slot *l=sequence(i,le,0,&a), *r=sequence(j,re,1,&b), *q=sequence(k,qe,2,&c);
            for (unsigned x=0;x<=4;++x) for (unsigned y=0;y<=4;++y) {
                unsigned expected=(a & ~(1u<<x)) | (b & ~(1u<<y));
                slot ok=try_weave(l,r,q,le,re,qe,slots,cache,
                                  x==4?NONE:keys[x],y==4?NONE:keys[y]);
                assert(ok==0 || (ok==1 && c==expected));
                /* On strictly ordered sequences the walk must be complete. */
                int sorted=1;
                for (slot *p=l;le-p>1;++p) sorted &= p[0]<p[1];
                for (slot *p=r;re-p>1;++p) sorted &= p[0]<p[1];
                for (slot *p=q;qe-p>1;++p) sorted &= p[0]<p[1];
                if (sorted) assert(ok==(c==expected));
                ++checks;
                accepted+=ok;
            }
        }
    assert(!munmap(arena,6*page));
    printf("archive walk %u checks, %u accepted\n",checks,accepted);
}
