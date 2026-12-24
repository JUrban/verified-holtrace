/* One bucket for all keys, including duplicates. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
extern uint64_t ht_find64(const struct record *, uint64_t, uint64_t);

int main(void) {
    long page = sysconf(_SC_PAGESIZE);
    assert(page > 0 && page % sizeof(struct record) == 0);
    uint8_t *p = mmap(NULL, 3 * page, PROT_NONE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED);
    assert(!ht_find64((struct record *)p, 0, 0));
    assert(!mprotect(p+page, page, PROT_READ | PROT_WRITE));
    struct record *records = (struct record *)(p+page);
    uint64_t count = page / sizeof(*records);
    for (uint64_t i = 0; i < count; ++i) {
        records[i] = (struct record){i << 32, i};
        assert(ht_find64(records, i+1, UINT64_MAX) == 0);
        for (uint64_t j = 0; j <= i; ++j) {
            assert(ht_find64(records, i+1, j << 32) == j+1);
            assert(ht_find64(records, i+1, (j << 32) + 1) == 0);
        }
    }
    records[count-1].key = 0;
    assert(ht_find64(records, count, 0) == count);
    assert(ht_find64(records, count-1, 0) == 1);
    records[count-1].prev = 1;
    assert(ht_find64(records, count, 1ULL << 32) == 0);
    assert(!munmap(p, 3 * page));
    puts("PASS: chained lookup with all keys colliding, guarded memory and duplicates");
}
