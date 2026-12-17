/* Type membership, multiple term IDs at the same type, and high fields. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
extern uint64_t ht_app(const struct record *, uint64_t, uint64_t, uint64_t);

static uint64_t pack(uint64_t a, uint64_t b) {
    return (UINT64_C(2) << 62) + (a << 31) + b;
}

int main(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    const size_t n = page/sizeof(struct record);
    uint8_t *p = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(p != MAP_FAILED && !mprotect(p+page,page,PROT_READ|PROT_WRITE));
    struct record *ty = (void *)(p+page);
    const uint64_t hi = (1u<<31)-1;
    for (size_t t = 1; t <= n; ++t) {
        uint64_t x = t % 2 ? hi : 1;
        uint64_t y = t % 2 ? 1 : hi;
        uint64_t f = (hi<<32)+t;
        uint64_t a = (UINT64_C(1)<<32)+x;
        ty[t-1] = (struct record){pack(x,y),UINT64_MAX};
        assert(ht_app(ty,f,a,y) == pack(hi,1));
        assert(ht_app(ty,f,a,2) == 0);
        assert(ht_app(ty,f,(UINT64_C(1)<<32)+2,y) == 0);
        for (unsigned bit = 0; bit < 64; ++bit) {
            ty[t-1].key = pack(x,y) ^ (UINT64_C(1)<<bit);
            assert(ht_app(ty,f,a,y) == 0);
        }
    }
    assert(!munmap(p,3*page));
    puts("PASS: function-type comparison, 31-bit IDs, all 64 single-bit mutations, guard pages");
}
