/* Common raw file and arena interface for the request runtime. */
#pragma once
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

struct input { const unsigned char *ptr; uint64_t len; };
struct insn { uint16_t opcode, k, j, pad; };
_Static_assert(sizeof(struct input) == 16 && sizeof(struct insn) == 8,
               "request ABI");

static void error(const char *s) {
    perror(s);
    exit(111);
}

static struct input load(const char *path) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) error(path);
    struct stat st;
    if (fstat(fd, &st) < 0) error(path);
    if (!S_ISREG(st.st_mode) || st.st_size < 0) {
        fprintf(stderr, "%s requires a regular file\n", path);
        exit(111);
    }
    const unsigned char *p = NULL;
    if (st.st_size) {
        p = mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
        if (p == MAP_FAILED) error(path);
    }
    if (close(fd) < 0) error(path);
    return (struct input){p, st.st_size};
}

static uint64_t limit(const char *s) {
    char *end;
    errno = 0;
    uint64_t value = strtoull(s, &end, 10);
    if (errno || *s < '0' || *s > '9' || *end) {
        fprintf(stderr, "invalid limit %s\n", s);
        exit(111);
    }
    return value;
}
