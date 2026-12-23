/* Loader for the experimental request machine. No HOLTrace parser,
   theorem selection, name translation, or suffix generation here. */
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
static const struct insn program[] = {
#define RQ(op,k,j) {op,k,j,0},
#include "requests.inc"
#undef RQ
};
_Static_assert(sizeof(program) == 9431 * 8, "program length");

extern uint64_t rq_check(const struct input *, uint64_t, unsigned char *,
                         unsigned char *, const struct insn *, uint64_t);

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

int main(int argc, char **argv) {
    uint64_t mib = 1024, ticks = UINT64_C(10000000000);
    int i = 1;
    while (i+1 < argc) {
        if (!strcmp(argv[i], "--mib")) mib = limit(argv[i+1]);
        else if (!strcmp(argv[i], "--ticks")) ticks = limit(argv[i+1]);
        else break;
        i += 2;
    }
    if (argc-i < 2 || !mib || mib >= (UINT64_C(1)<<43)) {
        fprintf(stderr, "usage: %s [--mib N] [--ticks N] goals.50 proof.50 [proof.50 ...]\n", argv[0]);
        return 111;
    }
    size_t count = argc-i, bytes = mib << 20;
    struct input *files = calloc(count, sizeof(*files));
    if (!files) error("descriptors");
    for (size_t j = 0; j < count; ++j) files[j] = load(argv[i+j]);
    unsigned char *arena = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (arena == MAP_FAILED) error("arena");
    uint64_t n = rq_check(files, count-1, arena, arena+bytes, program, ticks);
    if (!n) {
        fprintf(stderr, "rejected or resource limit reached\n");
        return 100;
    }
    printf("accepted %" PRIu64 " requests\n", n-1);
    return 0;
}
