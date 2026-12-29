/* Exercise the actual linked routines next to inaccessible pages. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

struct result { uint64_t value, ok; };
extern struct result ht_get64(const uint64_t *, uint64_t, uint64_t);
extern uint64_t ht_put64(uint64_t *, uint64_t, uint64_t, uint64_t);

static uint64_t entry(size_t i) {
    if (i == 0) return 0;
    if (i == 1) return UINT64_MAX;
    return UINT64_C(0x9e3779b97f4a7c15) * i;
}

static void test(uint64_t *a, uint64_t size) {
    for (uint64_t used = 0; used <= size; ++used) {
        struct result r = ht_get64(a, used, used);
        assert(!r.ok && !r.value);
        r = ht_get64(a, used, UINT64_MAX);
        assert(!r.ok && !r.value);
        for (uint64_t i = 0; i < used; ++i) {
            r = ht_get64(a, used, i);
            assert(r.ok == 1 && r.value == entry(used-1-i));
        }
        assert(ht_put64(a, used, size, entry(used)) ==
               (used < size ? used + 1 : 0));
    }
    assert(!ht_put64(a, UINT64_MAX, size, 1));
    for (uint64_t i = 0; i < size; ++i) assert(a[i] == entry(i));
}

int main(void) {
    const long page = sysconf(_SC_PAGESIZE);
    assert(page > 0 && page % sizeof(uint64_t) == 0);
    uint8_t *p = mmap(NULL, 3 * page, PROT_NONE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED);
    test((uint64_t *)p, 0);
    assert(!mprotect(p+page, page, PROT_READ | PROT_WRITE));
    test((uint64_t *)(p+page), page / sizeof(uint64_t));
    assert(!munmap(p, 3 * page));
    puts("arena: append, full, oversize, newest-first and guard-page checks passed");
}
