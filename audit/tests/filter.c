#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct record { uint64_t key, next; };
extern uint64_t ht_filter(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *);

enum { N = 256 };
static struct record actual[N+1], expected[N+1];
static uint64_t head, want, used;

static void check(uint64_t key, unsigned limit) {
    uint64_t id = 0;
    for (unsigned i = 0; i < used; i++)
        if (expected[i].key == key) id = i+1;
    uint64_t got = ht_filter(actual, used, limit, key, &head);
    if (!id && used < limit) {
        expected[used] = (struct record){key, used};
        id = ++used;
        want = (want & ~UINT64_C(0xffffffff)) | id | (UINT64_C(1) << (32+(key&31)));
    }
    assert(got == id && head == want);
    assert(!memcmp(actual, expected, sizeof(actual)));
}

int main(void) {
    check(0, 0);
    check(0, N);
    /* All different on the upper bits, all set the same mask bit. */
    for (uint64_t i = 1; i < 128; i++) check(i << 56, N);
    check(UINT64_MAX, used);
    check(UINT64_MAX, N);
    for (unsigned i = 0; i < 32; i++) check(i, N);
    uint64_t x = 1;
    for (int i = 0; i < 10000; i++) {
        x = x * UINT64_C(6364136223846793005) + 1;
        check((i&1) ? expected[x%used].key : x, N);
    }
    assert(used == N && (head>>32) == UINT32_MAX);
    puts("PASS: filtered chain, exact hits, false positives, full and empty tables");
}
