#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t ht_token(const unsigned char *, uint64_t);

static void check(const unsigned char *p, size_t n) {
    uint64_t w = 1;
    for (size_t i = 0; i < n; ++i) w = 256*w + p[i];
    assert(ht_token(p,n) == w);
}

int main(void) {
    const size_t page = sysconf(_SC_PAGESIZE);
    unsigned char *mem = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(mem != MAP_FAILED);
    assert(!mprotect(mem+page,page,PROT_READ|PROT_WRITE));
    check(mem,0);
    assert(ht_token(mem,8) == 0 && ht_token(mem,UINT64_MAX) == 0);
    for (size_t n = 1; n <= 7; ++n) {
        for (int end = 0; end < 2; ++end) {
            unsigned char *p = mem + (end ? 2*page-n : page);
            for (size_t i = 0; i < n; ++i) {
                for (int j = 0; j < 256; ++j) {
                    memset(p,0,n);
                    p[i] = j;
                    check(p,n);
                    memset(p,255,n);
                    p[i] = j;
                    check(p,n);
                }
            }
        }
    }
    assert(ht_token((const unsigned char *)"0bool",5) == 0x0130626f6f6c);
    assert(ht_token((const unsigned char *)"0ind",4) == 0x0130696e64);
    assert(ht_token((const unsigned char *)"fun",3) == 0x0166756e);
    assert(!munmap(mem,3*page));
    puts("Token reader passed guarded length and byte tests");
}
