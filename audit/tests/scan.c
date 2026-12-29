/* Exercise the machine ABI right against an inaccessible guard page. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct result { uint64_t value, left; };
extern struct result ht_scan32(const unsigned char *, uint64_t, const unsigned char *);
extern const unsigned char ht_digit_data[256];

static void check(const unsigned char *p, size_t n) {
    struct result r = ht_scan32(p, n, ht_digit_data);
    uint64_t acc = 0;
    for (; n; ++p, --n) {
        unsigned c = *p;
        if (c >= '0' && c <= '9') c -= '0';
        else if (c >= 'A' && c <= 'V') c -= 'A' - 10;
        else break;
        if (acc > (UINT64_MAX - c) / 32) {
            assert(r.left == UINT64_MAX);
            return;
        }
        acc = acc * 32 + c;
    }
    assert(r.value == acc && r.left == n);
}

static uint32_t seed = 99999;
static unsigned char next_byte(void) {
    seed = seed * 1664525u + 1013904223u;
    return seed >> 24;
}

int main(void) {
    size_t size = sysconf(_SC_PAGESIZE);
    unsigned char *base = mmap(NULL, 2 * size, PROT_READ | PROT_WRITE,
                              MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    assert(base != MAP_FAILED);
    unsigned char *end = base + size;
    assert(mprotect(end, size, PROT_NONE) == 0);
    check(end, 0);
    for (unsigned i = 0; i < 65536; ++i) {
        end[-2] = i >> 8;
        end[-1] = i;
        check(end - 2, 2);
    }
    const char *cases[] = {"FVVVVVVVVVVVV", "G000000000000", "FVVVVVVVVVVVV!",
                           "10000000000000", "000000000000000000000V"};
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); ++i) {
        size_t n = strlen(cases[i]);
        memcpy(end - n, cases[i], n);
        check(end - n, n);
    }
    for (int i = 0; i < 100000; ++i) {
        size_t n = next_byte() % 24;
        for (size_t j = 1; j <= n; ++j) {
            unsigned char b = next_byte();
            end[-(int)j] = (b < 224) ? "0123456789ABCDEFGHIJKLMNOPQRSTUV"[b%32] : next_byte();
        }
        check(end - n, n);
    }
    assert(munmap(base, 2 * size) == 0);
    puts("PASS: base-32 scanner, all byte pairs, boundaries, random prefixes and guard page");
}
