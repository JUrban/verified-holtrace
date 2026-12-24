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

/* Only the split build passes open descriptors between processes.
   Keep the original load function for the older launchers. */
#if defined(HT_SHEET) || defined(HT_SEARCH)
static struct input map_input(int fd, const char *path) {
#else
static struct input load(const char *path) {
    int fd = open(path, O_RDONLY);
#endif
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
#if !defined(HT_SHEET) && !defined(HT_SEARCH)
    if (close(fd) < 0) error(path);
#endif
    return (struct input){p, st.st_size};
}

#ifndef HT_SEARCH
#ifdef HT_SHEET
static struct input load(const char *path) {
    int fd = open(path, O_RDONLY);
    struct input s = map_input(fd, path);
    if (close(fd) < 0) error(path);
    return s;
}
#endif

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

/* Untrusted, optional second pass on rejection. These codes are outside
   the range of successful VM results. Never use them to change a verdict. */
extern uint64_t rq_diagnose(const struct input *, uint64_t, unsigned char *,
                            unsigned char *, const struct insn *, uint64_t);

static void diagnose(const struct input *files, uint64_t count, unsigned char *arena,
                     unsigned char *end, const struct insn *table, uint64_t ticks) {
    uint64_t n = rq_diagnose(files, count, arena, end, table, ticks);
    if (n == UINT64_MAX)
        fprintf(stderr, "diagnostic replay exhausted the arena (--mib)\n");
    else if (n == UINT64_MAX-1)
        fprintf(stderr, "diagnostic replay exhausted the instruction budget (--ticks)\n");
    else if (n == 0)
        fprintf(stderr, "diagnostic replay rejected before either VM limit\n");
    else
        fprintf(stderr, "diagnostic replay completed the goals stage within both VM limits\n");
}
#endif
