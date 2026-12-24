/* General mode enters rq_check directly, checks imports across a
   series of proofs and returns to C. In HT_SHEET streaming mode the
   descriptor builder and scan fall through to rq_check. All streaming builds
   return from rq_check to the proved arena builder. */
static const struct insn general_program[HT_RUNTIME_ROWS] = {
#define RQ(op,k,j) {op,k,j,0},
#ifdef HT_INTRO
#include "intro_general.inc"
#else
#include "general.inc"
#endif
#undef RQ
};
_Static_assert(sizeof(general_program)==HT_RUNTIME_ROWS*8,"general program length");
extern uint64_t rq_check(const struct input *, uint64_t, unsigned char *,
                         unsigned char *, const struct insn *, uint64_t);

static int general_check(struct input gs, struct input bs, int count, char **paths,
                         uint64_t mib, uint64_t ticks, int explain, int expect, uint64_t expected) {
    size_t bytes=mib<<20;
    struct input *files=calloc((size_t)count+1,sizeof(*files));
    if (!files) error("proof descriptors");
    files[0]=gs;
    files[1]=bs;
    for (int j=1; j<count; ++j) files[j+1]=load(paths[j]);
    unsigned char *arena=mmap(NULL,bytes,PROT_READ|PROT_WRITE,
                              MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
    if (arena==MAP_FAILED) error("general checker arena");
    uint64_t code=rq_check(files,count,arena,arena+bytes,general_program,ticks);
    if (!code) {
        if (explain) diagnose(files,count,arena,arena+bytes,general_program,ticks);
        else fprintf(stderr,"rejected or resource limit reached (try --diagnose)\n");
        return 100;
    }
    return report(code,expect,expected);
}
