#include <assert.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

struct result { uint64_t len, left; };
extern struct result line_test(const unsigned char *,uint64_t,const unsigned char **);
struct cursors { const unsigned char *payload; uint64_t len; const unsigned char *rest; };
extern struct result record_test(const unsigned char *,uint64_t,struct cursors *);

extern uint64_t header_test(const unsigned char *,uint64_t,const unsigned char **);
static void header(const unsigned char *p, size_t n) {
    const unsigned char *next;
    uint64_t left = header_test(p,n,&next);
    if (n >= 11 && !memcmp(p,"HOLTrace 1\n",11)) {
        assert(left == n-11 && next == p+11);
    } else assert(left == UINT64_MAX);
}

static size_t check(const unsigned char *p, size_t n) {
    const unsigned char *next;
    struct result r = line_test(p,n,&next);
    struct cursors out;
    struct result record = record_test(p,n,&out);
    for (size_t i = 0; i < n; ++i) {
        if (p[i] == 10) {
            assert(r.len == i && r.left == n-i-1 && next == p+i+1);
            if (i) {
                assert(record.len == p[0] && record.left == r.left);
                assert(out.payload == p+1 && out.len == i-1 && out.rest == next);
            } else assert(record.len == 0);
            return i+1;
        }
        if (p[i] < 32 || p[i] > 126) break;
    }
    assert(r.len == UINT64_MAX);
    assert(record.len == 0);
    return 0;
}

static void trace(const char *path) {
    int fd = open(path,O_RDONLY);
    assert(fd >= 0);
    struct stat s;
    assert(!fstat(fd,&s));
    size_t n = s.st_size, pos = 0, lines = 0;
    unsigned char *p = mmap(NULL,n,PROT_READ,MAP_PRIVATE,fd,0);
    assert(p != MAP_FAILED);
    header(p,n);
    while (pos < n) {
        size_t used = check(p+pos,n-pos);
        assert(used);
        pos += used;
        ++lines;
    }
    assert(!munmap(p,n) && !close(fd));
    printf("%s %zu bytes, %zu printable LF records, all opcodes, lengths and cursors matched\n",
           path,n,lines);
}

int main(int argc, char **argv) {
    if (argc > 1) {
        for (int i = 1; i < argc; ++i) trace(argv[i]);
        return 0;
    }
    size_t n = sysconf(_SC_PAGESIZE);
    unsigned char *p = mmap(NULL,3*n,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(p != MAP_FAILED);
    assert(!mprotect(p+n,n,PROT_READ|PROT_WRITE));
    unsigned char *end = p+2*n;
    check(end,0);
    for (size_t i = 0; i <= 11; ++i) {
        memcpy(end-i,"HOLTrace 1\n",i);
        header(end-i,i);
    }
    for (size_t i = 0; i < 11; ++i)
        for (unsigned j = 0; j < 256; ++j) {
            memcpy(end-11,"HOLTrace 1\n",11);
            (end-11)[i] = j;
            header(end-11,11);
        }
    memcpy(p+n,"HOLTrace 1\n",11);
    header(p+n,n);
    for (unsigned i = 0; i < 65536; ++i) {
        end[-2] = i >> 8;
        end[-1] = i;
        check(end-2,2);
        if (i < 256) check(end-1,1);
        end[-3] = i >> 8;
        end[-2] = i;
        end[-1] = 10;
        check(end-3,3);
    }
    /* Exercise every lane and misalignment up to a guard page.
       A nonprintable byte after an earlier LF must never matter. */
    for (size_t len=4;len<=19;len++) {
        unsigned char *q=end-len;
        for (size_t pos=0;pos<len;pos++)
            for (unsigned c=0;c<256;c++) {
                memset(q,126,len);
                q[len-1]=10;
                q[pos]=c;
                check(q,len);
                if (pos) {
                    q[pos-1]=10;
                    check(q,len);
                }
            }
    }
    memset(p+n,'~',n);
    assert(!check(p+n,n));
    for (size_t i = 0; i < n; ++i) {
        p[n+i] = 10;
        assert(check(p+n,n) == i+1);
        p[n+i] = ' ';
    }
    assert(!munmap(p,3*n));
    puts("PASS: header mutations and record framing at every page position, empty/truncated records and all byte pairs");
}
