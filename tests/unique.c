#include "../src/claims.h"
#include <assert.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t try_unique(struct ht_claims *, uint64_t *, uint64_t *, uint64_t *, uint32_t *);

int main(void) {
    size_t page=sysconf(_SC_PAGESIZE);
    char *area=mmap(0,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(area != MAP_FAILED && !mprotect(area+page,page,PROT_NONE));
    uint64_t *end=(uint64_t *)(area+page);
    struct ht_record types[2]={{0,0},{1,0}};
    struct ht_claims ctx={.rules.decl.types.records=types};
    uint64_t slots[8];
    uint32_t cache[9]={0,UINT32_MAX,0,9,10,9,11,12,13};
    for (unsigned j=0;j<8;++j)
        slots[j]=((uint64_t)(j+1)<<32) | (j==7?2u:1u);
    for (unsigned i=0;i<300000;++i) {
        uint64_t *p=end;
        int valid=1;
        for (unsigned code=i;code;) {
            unsigned j=--code&7;
            code>>=3;
            if (j==7) valid=0;
            for (uint64_t *q=p;q<end;++q)
                if (cache[j+1]==cache[*q+1]) valid=0;
            *--p=j;
        }
        assert(try_unique(&ctx,p,end,slots,cache)==(unsigned)valid);
    }
    assert(!munmap(area,2*page));
    puts("distinct Boolean projections: 300000 interval checks");
}
