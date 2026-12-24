/* Test the control flow separately from the transition implementation. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct run {
    const unsigned char *p;
    const unsigned char *end;
    size_t visited, stop;
    int eof;
};
extern uint64_t drive_test(const void *, size_t, struct run *);

uint64_t drive_callback(const unsigned char *p, size_t n, uint64_t op, struct run *r) {
    assert(!r->eof && r->visited < r->stop);
    if (!op) {
        assert(!n && p == r->end && p == r->p);
        r->eof = 1;
    } else {
        assert(r->p < r->end && p == r->p+1 && *r->p == op);
        const unsigned char *lf = memchr(p,'\n',r->end-p);
        assert(lf && (size_t)(lf-p) == n);
        for (const unsigned char *q = r->p; q < lf; ++q) assert(32 <= *q && *q <= 126);
        r->p = lf+1;
    }
    return ++r->visited != r->stop;
}

static void check(const unsigned char *buf, size_t n, size_t valid, int complete) {
    for (size_t k = 1; k <= valid+complete+1; ++k) {
        struct run r = {buf+(n < 11 ? n : 11), buf+n, 0, k, 0};
        uint64_t res = drive_test(buf,n,&r);
        assert(r.visited == (k <= valid ? k : valid+complete));
        assert(r.eof == (complete && k > valid));
        assert(res == (uint64_t)(complete && k > valid+1));
    }
}

int main(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    unsigned char *buf = mmap(NULL,2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(buf != MAP_FAILED && !mprotect(buf,page,PROT_READ|PROT_WRITE));
    unsigned char *end = buf + page;
    const char prefix[] = "HOLTrace 1\naA\n";
    for (size_t i = 0; i < sizeof prefix; ++i) {
        memcpy(end-i,prefix,i);
        check(end-i,i,i==14,i==11 || i==14);
    }
    for (size_t i = 0; i < 11; ++i)
        for (unsigned j = 0; j < 256; ++j) {
            if (j == (unsigned char)prefix[i]) continue;
            memcpy(end-14,prefix,14);
            (end-14)[i] = j;
            check(end-14,14,0,0);
        }
    for (unsigned j = 0; j < 256; ++j) {
        memcpy(end-16,prefix,14);
        end[-2] = j;
        end[-1] = '\n';
        int good = j >= 32 && j <= 126;
        check(end-16,16,1+good,good);
    }
    FILE *f = fopen("tests/pure.50","rb");
    assert(f);
    size_t n = fread(buf,1,page,f);
    assert(feof(f) && !fclose(f));
    memmove(end-n,buf,n);
    check(end-n,n,50,1);
    /* A long sequence verifies constant stack space and complete traversal. */
    size_t count = 1000000;
    unsigned char *many = malloc(11+2*count);
    assert(many);
    memcpy(many,prefix,11);
    for (size_t i = 0; i < count; ++i) memcpy(many+11+2*i,"!\n",2);
    struct run r = {many+11, many+11+2*count, 0, SIZE_MAX, 0};
    assert(drive_test(many,11+2*count,&r) == 1 && r.visited == count+1 && r.eof);
    free(many);
    assert(!munmap(buf,2*page));
    puts("PASS: header, empty body, fault boundaries, opcode mutations, stop at each callback, one million records");
}
