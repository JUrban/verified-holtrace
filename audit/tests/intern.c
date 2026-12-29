/* Compare the linked machine routine to an independent linear dictionary. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
extern uint64_t ht_intern64(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *);

static void test(struct record *records, size_t cap, size_t bins) {
    uint64_t *heads = calloc(bins, sizeof(uint64_t));
    uint64_t *keys = calloc(cap, sizeof(uint64_t));
    uint64_t *shadow = calloc(bins, sizeof(uint64_t));
    struct record *expected = calloc(cap, sizeof(*expected));
    assert(keys && heads && shadow && expected);
    size_t count = 0;
    for (size_t step = 0; step < 12*cap+7; ++step) {
        size_t i = step < cap ? step : (step*359) % (cap+5);
        uint64_t key = i == 0 ? 0 : i == 1 ? UINT64_MAX : UINT64_C(0x9e3779b97f4a7c15) * i;
        size_t slot = key % bins;
        size_t pos = 0;
        while (pos < count && keys[pos] != key) ++pos;
        uint64_t id = ht_intern64(records,count,cap,key,heads+slot);
        if (pos == count && count < cap) {
            keys[pos] = key;
            expected[pos] = (struct record){key,shadow[slot]};
            shadow[slot] = ++count;
        }
        assert(id == (pos < count ? pos+1 : 0));
        assert(!memcmp(expected, records, count * sizeof(*expected)));
        assert(!memcmp(shadow, heads, bins * sizeof(*heads)));
    }
    assert(count == cap);
    free(keys); free(heads); free(shadow); free(expected);
}

int main(void) {
    long page = sysconf(_SC_PAGESIZE);
    assert(page > 0 && page % sizeof(struct record) == 0);
    uint8_t *p = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(p != MAP_FAILED);
    uint64_t slot = 0;
    assert(!ht_intern64((struct record *)p,0,0,0,&slot) && !slot);
    assert(!mprotect(p+page,page,PROT_READ|PROT_WRITE));
    for (size_t bins = 1; bins < 512; bins = 2*bins+1)
        test((struct record *)(p+page),page/sizeof(struct record),bins);
    assert(!munmap(p,3*page));
    puts("PASS: exact dictionary contents, repeated IDs at capacity, all-colliding keys");
}
