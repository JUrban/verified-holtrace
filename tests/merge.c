#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>
extern uint64_t ht_merge(const uint32_t *, const uint32_t *, const uint32_t *, uint32_t, uint32_t);

static uint32_t *subset(unsigned bits, uint32_t *end) {
    *--end = UINT32_MAX;
    for (unsigned j = 4; j; --j)
        if (bits & (1u << j)) *--end = j;
    return end;
}

int main(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    char *arena = mmap(0, 6*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(arena != MAP_FAILED);
    for (unsigned i = 1; i < 6; i+=2)
        assert(!mprotect(arena+i*page,page,PROT_NONE));
    unsigned checks = 0;
    for (unsigned a = 0; a < 32; a+=2)
        for (unsigned b = 0; b < 32; b+=2)
            for (unsigned c = 0; c < 32; c+=2) {
                uint32_t *l = subset(a, (uint32_t *)(arena+page));
                uint32_t *r = subset(b, (uint32_t *)(arena+3*page));
                uint32_t *q = subset(c, (uint32_t *)(arena+5*page));
                for (unsigned x = 0; x <= 5; ++x)
                    for (unsigned y = 0; y <= 5; ++y) {
                        unsigned expected = (a & ~(1u<<x)) | (b & ~(1u<<y));
                        assert(ht_merge(l,r,q,x,y) == (expected == c));
                        ++checks;
                    }
            }
    assert(!munmap(arena,6*page));
    uint32_t high[] = {1, 0x7fffffffu, 0x80000000u, UINT32_MAX-1, UINT32_MAX};
    assert(ht_merge(high,high,high,0,0));
    assert(ht_merge(high,high+2,high+1,1,UINT32_MAX-1));
    assert(!ht_merge(high,high,high,0x80000000u,0x80000000u));
    printf("merge checks %u plus high keys\n",checks);
}
