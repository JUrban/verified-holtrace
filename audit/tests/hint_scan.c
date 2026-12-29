/* Differential tests and warm file timing for the external name scanner. */
#include <assert.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#include "hint_scan.h"

static void check(const uint8_t *p, const uint8_t *end) {
    const uint8_t *r=p;
    while (r<end && !(r[-1]=='\n' && (*r=='A' || *r=='C'))) r++;
    assert(r==next_declaration(p,end));
}

static void boundaries(uint8_t *p, size_t n) {
    memset(p-1,'Z',n+1);
    p[-1]='\n';
    check(p,p+n);
    for (size_t i=0;i<n;i++) {
        if (i) p[i-1]='\n';
        p[i]='A';
        check(p,p+n);
        p[i]='C';
        check(p,p+n);
        if (i>1) {
            p[0]='C';
            check(p,p+n);
            p[0]='Z';
        }
        if (i) p[i-1]='Z';
        p[i]='Z';
    }
}

static void tests(void) {
    size_t size=sysconf(_SC_PAGESIZE);
    uint8_t *m=mmap(NULL,3*size,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(m!=MAP_FAILED);
    uint8_t *page=m+size;
    assert(!mprotect(page,size,PROT_READ|PROT_WRITE));
    for (size_t n=0;n<=128;n++) {
        boundaries(page+1,n);
        boundaries(page+size-n,n);
    }
    uint8_t *p=page+1;
    memset(page,'Z',64);
    p[-1]='\n';
    for (int i=16;i<32;i++) {
        for (int j=0;j<256;j++) {
            for (int k=0;k<256;k++) {
                p[i-1]=j;
                p[i]=k;
                check(p,p+32);
            }
        }
        p[i-1]=p[i]='Z';
    }
    assert(!munmap(m,3*size));
    puts("declaration scanner passed byte-pair, lane and guard-page checks");
}

static double now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC,&t));
    return t.tv_sec+1e-9*t.tv_nsec;
}

static size_t scan(const uint8_t *data, size_t size, int fast, size_t *positions) {
    const uint8_t *p=data, *end=data+size;
    size_t n=0;
    while (p<end) {
        const uint8_t *q=memchr(p,'\n',end-p);
        assert(q);
        if (*p=='A' || *p=='C') {
            assert(n<8192);
            positions[n++]=p-data;
        }
        p=fast ? next_declaration(q+1,end) : q+1;
    }
    return n;
}

int main(int argc, char **argv) {
    if (argc==1) {
        tests();
        return 0;
    }
    assert(argc==2);
    int fd=open(argv[1],O_RDONLY);
    struct stat s;
    assert(fd>=0 && !fstat(fd,&s) && s.st_size>0);
    const uint8_t *data=mmap(NULL,s.st_size,PROT_READ,MAP_PRIVATE,fd,0);
    assert(data!=MAP_FAILED && !close(fd));
    assert(data[s.st_size-1]=='\n');
    static size_t offsets[2][8192];
    for (int pass=0;pass<5;pass++) {
        size_t rows[2];
        for (int i=0;i<2;i++) {
            int fast=(pass+i)%2;
            double start=now();
            rows[fast]=scan(data,s.st_size,fast,offsets[fast]);
            printf("%d %d %zu %.9f\n",pass+1,fast,rows[fast],now()-start);
        }
        assert(rows[0]==rows[1]);
        assert(!memcmp(offsets[0],offsets[1],rows[0]*sizeof(size_t)));
    }
    assert(!munmap((void *)data,s.st_size));
    return 0;
}
