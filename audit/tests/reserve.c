/* Poison every context word and guard the adjacent pages. The routine
   must compute addresses without dereferencing any of the new pointers. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern int exercise_reserve(uint64_t *, const uint64_t *, uint64_t, uint64_t);

static int check(uint64_t *ctx, uint64_t size, uint64_t mask, uint64_t verdict) {
    uint64_t inputs[12];
    for (size_t i=0; i<12; ++i) inputs[i]=UINT64_C(0xbadc0ffe00000000)+i;
    memset(ctx,0xa5,512);
    if (!exercise_reserve(ctx,inputs,size,verdict)) {
        fprintf(stderr,"register preservation failed\n");
        return 1;
    }
#define GB(i) ((uintptr_t)ctx+((uint64_t)(i)<<30))
    const uint64_t small=0xffffff, slots=1<<29;
    const uint64_t expected[64]={
        GB(1),0,small,GB(2), GB(4),0,small,GB(5), GB(8),0,mask,GB(16),
        GB(18),0,slots,GB(22),0,slots, 0,0,0,0,0,
        GB(26),slots,GB(30),slots, GB(35),0,mask,GB(43),
        GB(45),GB(47),0,GB(8),64*mask, GB(49),slots,0,
        GB(53),0,small,GB(54),GB(56), inputs[0],inputs[1],GB(57),
        inputs[2],inputs[3],0,0,inputs[4],inputs[5],inputs[6],inputs[7],inputs[8],inputs[9],
        GB(59),0,0,GB(60),1<<20,inputs[10],inputs[11]
    };
    for (size_t i=0;i<64;i++) if (ctx[i]!=expected[i]) {
        fprintf(stderr,"size %" PRIu64 " offset %zu got %" PRIx64 " expected %" PRIx64 "\n",
                size,8*i,ctx[i],expected[i]);
        return 1;
    }
    return 0;
}

int main(void) {
    size_t page=sysconf(_SC_PAGESIZE);
    unsigned char *p=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (p==MAP_FAILED || mprotect(p+page,page,PROT_READ|PROT_WRITE)) return 1;
    const uint64_t last[]={65536,4194304,268435456,2147483647,UINT64_MAX};
    const uint64_t mask[]={0x10000fff,0x1003ffff,0x10ffffff,0x17ffffff,0x1fffffff};
    for (size_t i=0;i<5;i++) {
        const uint64_t first=i ? last[i-1]+1 : 0;
        for (size_t j=0;j<2;j++) {
            uint64_t *ctx=(uint64_t *)(j ? p+2*page-512 : p+page);
            if (check(ctx,first,mask[i],0) || check(ctx,last[i],mask[i],123)) return 1;
        }
    }
    puts("arena builder: all 64 words, both ends of all five size ranges, guard pages");
    return 0;
}
