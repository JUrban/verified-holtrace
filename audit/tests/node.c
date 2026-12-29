/* Exercise seven-argument ABI, width rejection, collisions and capacity. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
extern uint64_t ht_node(struct record *, uint64_t, uint64_t, uint64_t *,
                        uint64_t, uint64_t, uint64_t);
extern uint64_t ht_bind(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *);

static const uint64_t mult = UINT64_C(0x61c88647);
static const uint64_t mask = (UINT64_C(1) << 31) - 1;

static uint64_t insert(struct record *base, size_t count, size_t capacity,
                       uint64_t *table, uint64_t k) {
    return ht_node(base,count,capacity,table,k>>62,(k>>31)&mask,k&mask);
}

int main(void) {
    const size_t page = sysconf(_SC_PAGESIZE);
    const size_t len = sizeof(uint64_t) << 24;
    const size_t n = page / sizeof(struct record);
    uint8_t *p = mmap(NULL,len+4*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(p != MAP_FAILED && n >= 4);
    uint64_t *table = (void *)(p+page);
    struct record *base = (void *)(p+len+2*page);
    const uint64_t invalid[] = {4,1u<<31,UINT64_C(1)<<32,UINT64_C(1)<<63,UINT64_MAX};
    for (size_t i = 0; i < sizeof(invalid)/sizeof(*invalid); ++i) {
        uint64_t v = invalid[i];
        assert(!ht_node(base,0,n,table,v,0,0));
        if (v > mask) {
            assert(!ht_node(base,0,n,table,0,v,0));
            assert(!ht_node(base,0,n,table,0,0,v));
        }
    }
    assert(!mprotect(table,len,PROT_READ|PROT_WRITE));
    assert(!insert(base,0,0,table,0) && !table[0]);
    assert(!mprotect(base,page,PROT_READ|PROT_WRITE));
    /* Choose distinct packed keys whose hashes alternate between zero and the capacity bit. */
    uint64_t inv = 1;
    for (int i = 0; i < 6; ++i) inv *= 2 - mult*inv;
    assert(inv*mult == 1);
    for (size_t i = 0; i < n; ++i) {
        uint64_t k = i == 1 ? UINT64_MAX : inv * ((i&1) ? -i : i);
        size_t slot = (mult*k >> 32) & n & 0xffffff;
        uint64_t head = table[slot];
        assert(insert(base,i,n,table,k) == i+1);
        assert(table[slot] == i+1 && base[i].key == k && base[i].prev == head);
    }
    for (size_t i = 0; i < n; ++i) {
        assert(ht_bind(base,n,n,base[i].key,table) == i+1);
        assert(insert(base,n,n,table,base[i].key) == i+1);
    }
    assert(!insert(base,n,n,table,inv*n));
    assert(!munmap(p,len+4*page));
    puts("PASS: checked fields, hash extremes, colliding IDs, full dictionary, guard pages");
}
