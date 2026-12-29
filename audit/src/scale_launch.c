/* Map two original files. The native front end reads the goals and the
   very same word arrays as the proof engine. No suffix or new proof. */
#include "file_task.h"
#include "request_io.h"

static const struct insn program[9467] = {
#define RQ(op,k,j) {op,k,j,0},
#include "scale.inc"
#undef RQ
};

struct call {
    const struct input *files;
    uint64_t count;
    unsigned char *arena, *end;
    const struct insn *table;
    uint64_t ticks;
};
struct verdict { uint64_t accepted, code; };
_Static_assert(sizeof(struct call) == 48 && sizeof(struct verdict) == 16, "scale ABI");

extern struct verdict ht_scale_call(const uint8_t *, uint64_t, void *, const struct call *);
extern const struct vector *ht_suggest(const uint8_t *, size_t, size_t *)
    __attribute__((weak));

/* One call per process, through the published memory allocator. */
static struct call front;
static struct verdict answer;
static int called;

struct context;
uint64_t ht_cached(const uint8_t *bs, uint64_t len, struct context *ctx) {
    called = 1;
    answer = ht_scale_call(bs, len, ctx, &front);
    return answer.accepted;
}

static struct input octets(struct vector v) {
    if (v.count > SIZE_MAX/2) exit(111);
    return (struct input){(const unsigned char *)v.words, 2*v.count};
}

/* HTTASK01 is only a way to supply guesses. Check lengths before slicing.
   Copy for alignment. The front end checks the values on every call. */
static int take(struct input *s, uint64_t *n) {
    if (s->len < 8) return 0;
    memcpy(n, s->ptr, 8);
    s->ptr += 8;
    s->len -= 8;
    return 1;
}

static const struct vector *hints_file(struct input s, size_t *count) {
    uint64_t n;
    if (s.len < 16 || memcmp(s.ptr, "HTTASK01", 8)) return NULL;
    s.ptr += 8;
    s.len -= 8;
    if (!take(&s, &n) || n >= s.len/10) return NULL;
    struct vector *v = calloc(n+1, sizeof(*v));
    if (!v) error("vectors");
    for (size_t i = 0; i <= n; ++i) {
        uint64_t k;
        if (!take(&s, &k) || !k || k > s.len/2) return NULL;
        uint16_t *p = malloc(2*k);
        if (!p) error("words");
        memcpy(p, s.ptr, 2*k);
        v[i] = (struct vector){p, k};
        s.ptr += 2*k;
        s.len -= 2*k;
    }
    *count = n+1;
    return s.len ? NULL : v;
}

int main(int argc, char **argv) {
    uint64_t mib = 1024, ticks = UINT64_C(10000000000);
    const char *path = NULL;
    int i = 1, huge = 0, explain = 0;
    for (; i < argc; ++i) {
        if (!strcmp(argv[i], "--huge-pages")) huge = 1;
        else if (!strcmp(argv[i], "--diagnose")) explain = 1;
        else if (!strcmp(argv[i], "--hints") && i+1 < argc && !path) path = argv[++i];
        else if (!strcmp(argv[i], "--mib") && i+1 < argc) mib = limit(argv[++i]);
        else if (!strcmp(argv[i], "--ticks") && i+1 < argc) ticks = limit(argv[++i]);
        else break;
    }
    if (argc-i != 2 || !mib || mib >= (UINT64_C(1)<<43) || (!path && !ht_suggest)) {
        fprintf(stderr, "usage: %s %s [--huge-pages] [--diagnose] [--mib N] [--ticks N] goals.50 proof.50\n",
                argv[0], ht_suggest ? "[--hints FILE.task]" : "--hints FILE.task");
        return 111;
    }
    struct input gs = load(argv[i]), bs = load(argv[i+1]);
    if (!bs.len || !gs.len) {
        fprintf(stderr, "empty goals or proof file\n");
        return 100;
    }
    size_t count = 0;
    const struct vector *rows = path ? hints_file(load(path), &count)
                                     : ht_suggest(bs.ptr, bs.len, &count);
    if (!rows || !count || count > SIZE_MAX/sizeof(struct input)-4) {
        fprintf(stderr, "no usable comparison hints\n");
        return 100;
    }
    struct input *files = calloc(count+4, sizeof(*files));
    if (!files) error("descriptors");
    files[0] = gs;
    files[1] = octets(rows[0]);
    for (size_t j = 0; j < 3; ++j) files[2+j] = octets(ht_standard[j]);
    for (size_t j = 1; j < count; ++j) files[4+j] = octets(rows[j]);
    size_t bytes = mib << 20;
    unsigned char *arena = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                                MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (arena == MAP_FAILED) error("goals arena");
    front = (struct call){files, count+3, arena, arena+bytes, program, ticks};
    const char *absent[] = {NULL};
    struct file_result result = {0, 0};
    int status = ht_file_check(bs.ptr, bs.len, huge, rows[0], rows+1, count-1, absent, &result);
    if (!called) return status ? status : 100; /* loader already reported the error */
    if (status || answer.accepted != 1 || !answer.code) {
        if (result.claims)
            fprintf(stderr, "proof engine rejected after %" PRIu64 " claims (fixed limits possible)\n",
                    result.claims);
        else if (explain)
            diagnose(files, count+3, arena, arena+bytes, program, ticks);
        else
            fprintf(stderr, "rejected before the first proof claim (try --diagnose)\n");
        return status ? status : 100;
    }
    printf("accepted %" PRIu64 " requests\n", answer.code-1);
    return 0;
}
