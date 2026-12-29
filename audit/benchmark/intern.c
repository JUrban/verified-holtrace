/* One process per sample, measuring one warmed key pass. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

struct record { uint64_t key, prev; };
typedef uint64_t intern_fn(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *);
extern intern_fn ht_intern64, ht_intern_fast;

static double now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

static uint64_t idx(uint64_t k) {
    return k * UINT64_C(0x9e3779b97f4a7c15) >> 40;
}

int main(int argc, char **argv) {
    assert(argc == 2 && !fseek(stdin, 0, SEEK_END));
    long len = ftell(stdin);
    assert(len > 0 && len % 8 == 0);
    rewind(stdin);
    const size_t n = len / 8;
    uint64_t *keys = malloc(len);
    const size_t bins = 1u << 24;
    uint64_t *heads = malloc(bins * sizeof(*heads));
    struct record *records = malloc(n * sizeof(*records));
    assert(keys && heads && records && fread(keys, 8, n, stdin) == n);
    memset(records, 0xcc, n * sizeof(*records));
    memset(heads, 0xff, bins * sizeof(*heads));
    __asm__ volatile("" : : "r"(heads), "r"(records) : "memory");
    memset(heads, 0, bins * sizeof(*heads));
    intern_fn *fn = !strcmp(argv[1],"base") ? ht_intern64 : ht_intern_fast;
    int prefetch = !strcmp(argv[1],"ahead");
    size_t count = 0;
    uint64_t sum = 0;
    double start = now();
    for (size_t i = 0; i < n; ++i) {
        if (prefetch && i+32 < n) __builtin_prefetch(heads+idx(keys[i+32]),1);
        uint64_t id = fn(records, count, n, keys[i], heads+idx(keys[i]));
        count += id > count;
        sum = (sum * 31) + id;
    }
    double elapsed = now() - start;
    /* Check every key is reachable under its hash and count all entries. */
    size_t found = 0;
    for (size_t i = 0; i < bins; ++i) {
        for (size_t h = heads[i]; h; h = records[h-1].prev) {
            assert(h <= count && records[h-1].prev < h && idx(records[h-1].key) == i);
            ++found;
        }
    }
    assert(count == found);
    printf("%zu %zu %" PRIu64 " %.9f\n", n, count, sum, elapsed);
    free(keys); free(heads); free(records);
}
