/* Differential tests and optional warm-input timing for the exact scanner.
   The reference regards even an unterminated final line as a record. */
#include <assert.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#ifdef NDEBUG
#error "run with assertions enabled"
#endif

typedef unsigned char byte;
extern size_t scan_test(const byte *, size_t, byte *, unsigned);
static const char *names[] = {"scalar", "avx", "v1"};

static size_t reference(const byte *p, size_t n, byte *out) {
    size_t i = 0, used = 0;
    while (i < n) {
        size_t start = i;
        while (i < n && p[i++] != '\n') {}
        if (p[start] == 'C' || p[start] == 'A') {
            memcpy(out+used, p+start, i-start);
            used += i-start;
        }
    }
    return used;
}

static byte *mapping(size_t n) {
    byte *p = mmap(NULL, n, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED);
    return p;
}

static byte *guarded(size_t page) {
    byte *p = mapping(3*page);
    assert(!mprotect(p, page, PROT_NONE));
    assert(!mprotect(p+2*page, page, PROT_NONE));
    return p+2*page;
}

static int modes[3], runs;
static size_t cases;
static void check(byte *input, size_t n, byte *end) {
    byte expected[1024], *out = end-n;
    assert(n <= sizeof(expected));
    size_t m = reference(input, n, expected);
    for (int j = 0; j < runs; j++) {
        memset(out-1, 0xcd, n+1);
        assert(scan_test(input, n, out, modes[j]) == m);
        assert(!m || !memcmp(expected, out, m));
        assert(out[-1] == 0xcd);
        for (size_t i = m; i < n; i++) assert(out[i] == 0xcd);
    }
    cases++;
}

static uint32_t seed = 0x17a63;
static uint32_t sample(void) {
    seed = seed*1664525u+1013904223u;
    return seed >> 8;
}

static void test(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    assert(page > 1024);
    byte *end = guarded(page), *out = guarded(page);
    for (size_t n = 0; n <= 256; n++) {
        byte *p = end-n;
        memset(p, 'A', n);
        check(p, n, out);
        memset(p, '\n', n);
        check(p, n, out);
        memset(p, 'x', n);
        check(p, n, out);
    }
    /* Every possible byte after LF at each position of two windows.
       Include short tails where the probe must avoid the guard page. */
    for (size_t n = 2; n <= 51; n++)
        for (size_t i = 0; i+1 < n && i <= 32; i++) {
            byte *p = end-n;
            memset(p, 'x', n);
            p[i] = '\n';
            for (int tag = 0; tag < 256; tag++) {
                p[i+1] = tag;
                check(p, n, out);
            }
        }
    for (int j = 0; j < 20000; j++) {
        size_t n = sample()%1025;
        byte *p = end-n;
        for (size_t i = 0; i < n; i++) {
            uint32_t r = sample();
            p[i] = r%8 < 3 ? (byte)"AC\n"[r%8] : (byte)r;
        }
        check(p, n, out);
    }
    printf("%zu scanner cases matched the reference in", cases);
    for (int j = 0; j < runs; j++) printf(" %s", names[modes[j]]);
    puts("");
}

static double now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    return t.tv_sec+1e-9*t.tv_nsec;
}

static void measure(const char *file) {
    int fd = open(file, O_RDONLY);
    struct stat st;
    assert(fd >= 0 && !fstat(fd, &st) && st.st_size > 0);
    size_t n = st.st_size;
    byte *input = mmap(NULL, n, PROT_READ, MAP_PRIVATE, fd, 0);
    assert(input != MAP_FAILED);
    byte *expected = mapping(n), *out = mapping(n);
    size_t m = reference(input, n, expected);
    printf("%zu bytes, %zu declaration bytes\n", n, m);
    /* All six orders of three runs. With two runs, alternate. */
    for (int k = 0; k < 6; k++) {
        for (int j = 0; j < runs; j++) {
            int id = modes[((runs == 3 ? k/2 : 0)+(k%2 ? runs-j-1 : j))%runs];
            memset(out, 0xcd, m);
            double t = now();
            size_t actual = scan_test(input, n, out, id);
            double seconds = now()-t;
            assert(actual == m && !memcmp(out, expected, m));
            printf("%d %s %.6f s %.3f GB/s\n", k+1, names[id], seconds, 1e-9*n/seconds);
            fflush(stdout);
        }
    }
}

int main(int argc, char **argv) {
    modes[runs++] = 0;
    if (__builtin_cpu_supports("avx")) modes[runs++] = 1;
#ifdef OLD_SCAN
    modes[runs++] = 2;
#endif
    test();
    for (int i = 1; i < argc; i++) measure(argv[i]);
    return 0;
}
