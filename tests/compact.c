/* Compare the complete binder against a flat list of seen keys.
   Check the entire bucket array and link representation after every call. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct record { uint64_t key, next; };
extern uint64_t ht_bind(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *);

enum { N = 256 };
static struct record actual[N+1], expected[N+1];
static uint64_t buckets[N+2], wanted[N+2], used;

static void reset(void) {
    used = 0;
    memset(actual, 0, sizeof actual);
    memset(expected, 0, sizeof expected);
    memset(buckets, 0, sizeof buckets);
    memset(wanted, 0, sizeof wanted);
}

static unsigned bucket(uint64_t key, unsigned limit) {
    uint32_t mix = key * UINT64_C(0x61c3c031) >> 36;
#ifdef HT_NEAR_HASH
    uint32_t a = (key>>31)&0x7fffffff, b = key&0x7fffffff;
    return ((a>b ? a : b) + (mix&1023)) & 0x0fffffff & limit;
#else
    return mix & limit;
#endif
}

static void check(uint64_t key, unsigned limit) {
    assert(used <= limit && limit <= N);
    uint64_t id = 0;
    for (unsigned i = 0; i < used; i++)
        if (expected[i].key == key) id = i+1;
    uint64_t got = ht_bind(actual, used, limit, key, buckets);
    if (!id && used < limit) {
        unsigned b = bucket(key, limit);
        uint64_t old = wanted[b];
        expected[used] = (struct record){key, (uint32_t)old};
        id = ++used;
        wanted[b] = (old & (UINT64_C(0xffffffff) << 32)) |
                    (UINT64_C(1) << (32 + (key & 31))) | 2*id;
    }
    assert(got == id);
    assert(!memcmp(actual, expected, sizeof actual));
    assert(!memcmp(buckets, wanted, sizeof buckets));
}

int main(void) {
    check(UINT64_MAX, 0);
    check(0, 1);
    check(0, 1);
    check(1, 1);
    check(UINT64_C(1) << 63, 1);
    reset();
#ifdef HT_NEAR_HASH
    /* Many distinct keys in one bucket with one residue. */
    uint64_t k = 0;
    while (used < N) {
        k += 32;
        if (!bucket(k,N)) check(k,N);
    }
    assert(buckets[0] == (UINT64_C(1) << 32) + 2*N);
    for (unsigned i = 0; i < N; i++) check(expected[i].key, N);
    do { k += 32; } while (bucket(k,N));
    check(k, N);
#else
    check(0, N);
    check(1, N);
    assert(buckets[0] == (UINT64_C(3) << 32) + 4 && actual[1].next == 2);
    /* All keys have the same bucket and residue. */
    for (uint64_t i = 1; i < N-1; i++) check(i << 45, N);
    assert(used == N && buckets[0] == (UINT64_C(3) << 32) + 2*N);
    for (unsigned i = 0; i < N; i++) check(expected[i].key, N);
    check(UINT64_C(999) << 45, N);
    check(31, N);
#endif
    for (unsigned limit = 127; limit <= 256; limit += 43) {
        reset();
        uint64_t x = 1;
        for (int i = 0; i < 10000; i++) {
            x = x * UINT64_C(6364136223846793005) + 1;
            check((i & 1) ? expected[x % used].key : x, limit);
        }
        assert(used == limit);
    }
    puts("PASS: filtered binder, 256-deep chain, full hits and misses");
}
