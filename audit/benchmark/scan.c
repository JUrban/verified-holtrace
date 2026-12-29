/* Isolated scalar magnitude benchmark on preloaded numeric arguments.
   Each argument ends in LF. The measured interval includes advancing the
   cursor and accumulating a checksum, and excludes trace extraction. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

struct scan { uint64_t value, left; };
extern struct scan baseline(const unsigned char *, uint64_t, const unsigned char *);
extern struct scan ht_scan32(const unsigned char *, uint64_t, const unsigned char *);
extern const unsigned char ht_digit_data[256];

static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

int main(void) {
    if (fseek(stdin, 0, SEEK_END)) abort();
    long len = ftell(stdin);
    if (len <= 0) abort();
    rewind(stdin);
    unsigned char *data = malloc(len);
    if (!data || fread(data, 1, len, stdin) != (size_t)len) abort();
    uint64_t expected = 0;
    for (unsigned round = 0; round < 12; ++round) {
        int which = (round ^ (round >> 1)) & 1;
        uint64_t count = 0, sum = 0, n = len;
        const unsigned char *p = data;
        struct scan (*scan)(const unsigned char *, uint64_t, const unsigned char *)
            = which ? ht_scan32 : baseline;
        double start = now();
        while (n) {
            struct scan r = scan(p, n, ht_digit_data);
            if (!r.left || r.left >= n) abort();
            p += n - r.left;
            if (*p++ != 10) abort();
            n = r.left - 1;
            ++count;
            sum = sum * 33 + r.value;
        }
        double elapsed = now() - start;
        if (round == 0) expected = sum;
        if (expected != sum) abort();
        printf("%d %ld %" PRIu64 " %" PRIu64 " %.9f\n", which, len, count, sum, elapsed);
    }
    free(data);
}
