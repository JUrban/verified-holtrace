#pragma once
#include "wire.hpp"
#include <cstring>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

struct File {
    const char *data;
    size_t size;
    explicit File(const char *path) {
        int fd=open(path,O_RDONLY);
        struct stat st;
        check(fd>=0 && !fstat(fd,&st) && st.st_size>=11);
        size=st.st_size;
        data=(const char *)mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
        check(data!=MAP_FAILED && !close(fd));
    }
    ~File() { munmap((void*)data,size); }
};

struct PackedOutput {
    FILE *out;
    bool last=false;
    static bool digit(char c) {
        return ('0'<=c && c<='9') || ('A'<=c && c<='V');
    }
    void bytes(const char *p, const char *q) {
        check(p<=q && fwrite(p,1,q-p,out)==size_t(q-p));
    }
    void suffix(const char *p, const char *q) {
        if (p==q) return;
        if (last && digit(*p)) putc(' ',out);
        bytes(p,q);
        last=digit(q[-1]);
    }
    void arg(Id id, Id count) {
        check(id<count);
        Id diff=count-id;
        char buf[16], *q=buf+sizeof buf, *p=q;
        if (diff<=10) *--p="!@#$%^&*()"[diff-1];
        else {
            auto width=[](Id n) {int w=1;while(n>=32) {n/=32; ++w;}return w;};
            bool relative=diff<id && width(diff)+1<=width(id);
            Id n=relative?diff:id;
            do { *--p="0123456789ABCDEFGHIJKLMNOPQRSTUV"[n%32]; n/=32; } while(n);
            if (relative) *--p='-';
        }
        suffix(p,q);
    }
};
