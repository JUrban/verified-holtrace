/* Loader for the experimental request machine. No HOLTrace parser,
   theorem selection, name translation, or suffix generation here. */
#include "request_io.h"

static const struct insn program[] = {
#define RQ(op,k,j) {op,k,j,0},
#include "requests.inc"
#undef RQ
};
_Static_assert(sizeof(program) == 9467 * 8, "program length");

extern uint64_t rq_check(const struct input *, uint64_t, unsigned char *,
                         unsigned char *, const struct insn *, uint64_t);

int main(int argc, char **argv) {
    uint64_t mib = 1024, ticks = UINT64_C(10000000000);
    int i = 1, explain = 0;
    while (i+1 < argc) {
        if (!strcmp(argv[i], "--diagnose")) { explain = 1; ++i; continue; }
        if (!strcmp(argv[i], "--mib")) mib = limit(argv[i+1]);
        else if (!strcmp(argv[i], "--ticks")) ticks = limit(argv[i+1]);
        else break;
        i += 2;
    }
    if (argc-i < 2 || !mib || mib >= (UINT64_C(1)<<43)) {
        fprintf(stderr, "usage: %s [--diagnose] [--mib N] [--ticks N] goals.50 proof.50 [proof.50 ...]\n", argv[0]);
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
        if (explain) diagnose(files, count-1, arena, arena+bytes, program, ticks);
        else fprintf(stderr, "rejected or resource limit reached (try --diagnose)\n");
        return 100;
    }
    printf("accepted %" PRIu64 " requests\n", n-1);
    return 0;
}
