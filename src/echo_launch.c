/* The front end sees the last proof byte, the complete appendix, and
   the same word vectors used in the subsequent streaming call. */
#include "file_task.h"
#include "request_io.h"

#ifdef HT_SHEET
#define HT_RUNTIME_ROWS 9775
#else
#define HT_RUNTIME_ROWS 9467
#endif

static const struct insn program[HT_RUNTIME_ROWS] = {
#define RQ(op,k,j) {op,k,j,0},
#ifdef HT_SHEET
#include "sheet.inc"
#elif defined(HT_INTRO)
#include "intro.inc"
#elif defined(HT_GOALS)
#include "goals.inc"
#else
#include "echo.inc"
#endif
#undef RQ
};

struct call {
    const struct input *files;
    uint64_t count;
    unsigned char *arena, *end;
    const struct insn *table;
    uint64_t ticks;
#ifdef HT_SHEET
    uint64_t proof_length, avx;
#endif
};
struct verdict { uint64_t accepted, code; };
#ifdef HT_SHEET
_Static_assert(offsetof(struct call,proof_length)==48 && offsetof(struct call,avx)==56 && sizeof(struct verdict)==16, "sheet ABI");
#define HT_EXTRA 1
#else
_Static_assert(sizeof(struct call) == 48 && sizeof(struct verdict) == 16, "stream ABI");
#define HT_EXTRA 0
#endif
#ifdef HT_SHEET
#include "echo_spawn.h"
#endif

static struct call front;
static struct verdict answer;
static int called;
#ifdef HT_RESERVE
#include "reserve_launch.h"
#else
extern struct verdict ht_scale_call(const uint8_t *, uint64_t, void *, const struct call *);
struct context;
uint64_t ht_cached(const uint8_t *bs, uint64_t len, struct context *ctx) {
    called = 1;
    answer = ht_scale_call(bs, len, ctx, &front);
    return answer.accepted;
}
#endif

#ifndef HT_SHEET
static struct input octets(struct vector v) {
    if (v.count > SIZE_MAX/2) exit(111);
    return (struct input){(const unsigned char *)v.words, 2*v.count};
}

#endif

static int take(struct input *s, uint64_t *n) {
    if (s->len < 8) return 0;
    memcpy(n, s->ptr, 8);
    s->ptr += 8;
    s->len -= 8;
    return 1;
}

static const struct vector *unpack(struct input s, size_t *count, const char **suffix, size_t *size) {
    if (s.len < 24 || memcmp(s.ptr, "HTECHO01", 8)) return NULL;
    s.ptr += 8;
    s.len -= 8;
    if (!take(&s,count) || !take(&s,size) || !*count || *size > s.len ||
        *count > (s.len-*size)/10) return NULL;
    struct vector *v = calloc(*count,sizeof(*v));
    if (!v) error("vectors");
    for (size_t j=0; j<*count; ++j) {
        size_t k;
        if (!take(&s,&k) || !k || k > s.len/2) return NULL;
        v[j] = (struct vector){(const uint16_t *)s.ptr, k};
        s.ptr += 2*k;
        s.len -= 2*k;
    }
    *suffix = (const char *)s.ptr;
    return *size == s.len ? v : NULL;
}

#include "echo_hints.h"

static int report(uint64_t code, int expect, uint64_t expected) {
    if (expect && code-1!=expected) {
        fprintf(stderr,"expected %" PRIu64 " requests, checked %" PRIu64 "\n",expected,code-1);
        return 100;
    }
    printf("accepted %" PRIu64 " requests\n",code-1);
    return 0;
}

#ifdef HT_GOALS
#include "goal_route.h"
#ifdef HT_SHEET
static inline uint64_t reader_units(size_t length) {
    uint64_t units=1+(length-1)/(4*1024*1024);
    if (units>16) units=16;
    return units;
}
#endif
#endif

int main(int argc, char **argv) {
    uint64_t mib=1024, ticks=UINT64_C(10000000000), expected=0;
    const char *in=NULL, *out=NULL;
    int i=1, huge=0, explain=0, expect=0, mib_set=0, ticks_set=0, large_spec=0;
#ifdef HT_GOALS
    int stream=0, general=0;
#endif
    for (; i<argc; ++i) {
        if (!strcmp(argv[i],"--huge-pages")) huge=1;
#ifdef HT_GOALS
        else if (!strcmp(argv[i],"--stream")) stream=1;
        else if (!strcmp(argv[i],"--general")) general=1;
#endif
        else if (!strcmp(argv[i],"--diagnose")) explain=1;
        else if (!strcmp(argv[i],"--hints") && i+1<argc && !in) in=argv[++i];
        else if (!strcmp(argv[i],"--save-hints") && i+1<argc && !out) out=argv[++i];
        else if (!strcmp(argv[i],"--mib") && i+1<argc) { mib=limit(argv[++i]); mib_set=1; }
        else if (!strcmp(argv[i],"--ticks") && i+1<argc) { ticks=limit(argv[++i]); ticks_set=1; }
        else if (!strcmp(argv[i],"--expect") && i+1<argc && !expect) {
            expected=limit(argv[++i]);
            expect=1;
        } else break;
    }
#ifdef HT_GOALS
    if (in || out) stream=1;
    int bad=argc-i<2 || (stream && (general || argc-i!=2));
#else
    int bad=argc-i!=2;
#endif
    if (bad || !mib || mib>=(UINT64_C(1)<<43) || (in && out)) {
        fprintf(stderr,"usage: %s "
#ifdef HT_GOALS
                "[--general | --stream] "
#endif
                "[--hints FILE | --save-hints NEW_FILE] [--expect N] "
                "[--huge-pages] [--diagnose] [--mib N] [--ticks N] goals.50 proof.50"
#ifdef HT_GOALS
                " [proof.50 ...]"
#endif
                "\n",argv[0]);
        return 111;
    }
#ifdef HT_SHEET
    /* Both processes see the same open files. Only the loader checks. */
    int goals_fd=open(argv[i],O_RDONLY);
    struct input gs=map_input(goals_fd,argv[i]);
    int proof_fd=open(argv[i+1],O_RDONLY);
    struct input bs=map_input(proof_fd,argv[i+1]);
#else
    struct input gs=load(argv[i]), bs=load(argv[i+1]);
#endif
#ifdef HT_GOALS
#ifdef HT_STATEMENTS
    fprintf(stderr,"reading goals as statements only, checking proofs in the following files\n");
    /* The VM proof still requires finite fuel. Allow its full word range
       unless the caller asked for an earlier stop. */
    if (!ticks_set) ticks=UINT64_MAX;
#endif
    int use_general=!stream && (general || argc-i>2 || bs.len<=128*1024);
#ifdef HT_STATEMENTS
    /* Both modes can have a large unpruned first file. */
    large_spec=gs.len>128*1024;
    if (large_spec) {
        uint64_t units=reader_units(gs.len);
        if (!mib_set) mib=4096*units;
    }
#endif
    /* A routing heuristic only. No fallback on rejection. */
    if (use_general) {
#ifdef HT_SHEET
        if (close(goals_fd) || close(proof_fd)) error("input file");
#endif
        if (explain) fprintf(stderr,"using the general checker\n");
        return general_check(gs,bs,argc-i-1,argv+i+1,mib,ticks,explain,expect,expected);
    }
    if (explain) fprintf(stderr,"using the streaming checker\n");
#ifdef HT_STACK_ARCHIVE
    if (!select_work_stack(explain)) return 100;
#endif
#ifndef HT_STATEMENTS
    /* The strict reader keeps its historical streaming-only allowance. */
    large_spec=gs.len>128*1024;
#endif
#endif
#ifndef HT_STATEMENTS
    if (large_spec) {
        uint64_t units=1;
#ifdef HT_SHEET
        /* Reserve one reader arena for the whole call. Allow another
           4 GiB per 4 MiB of goals, up to 64 GiB. Never size this from
           the proof, which is consumed by the separate streaming engine. */
        units=reader_units(gs.len);
#endif
        if (!mib_set) mib=4096*units;
        if (!ticks_set) ticks=UINT64_C(50000000000)*units;
    }
#endif
    if (!bs.len || !gs.len) {
        fprintf(stderr,"empty goals or proof file\n");
        return 100;
    }
    size_t count=0, size=0;
    const char *suffix=NULL;
#ifdef HT_SHEET
    struct input hints=in ? load(in) : search_hints(goals_fd,proof_fd);
    if (close(goals_fd) || close(proof_fd)) error("input file");
    const struct vector *rows=unpack(hints,&count,&suffix,&size);
#else
    const struct vector *rows=in ? unpack(load(in),&count,&suffix,&size) :
        ht_echo_propose(gs.ptr,gs.len,bs.ptr,bs.len,&count,&suffix,&size);
#endif
    if (!rows || !count || count > SIZE_MAX/sizeof(struct input)-5-HT_EXTRA ||
        !size || size>SIZE_MAX-bs.len) {
        fprintf(stderr,"no usable comparison hints\n");
        return 100;
    }
    if (out) save(out,rows,count,suffix,size);
    unsigned char *file=mmap(NULL,bs.len+size,PROT_READ|PROT_WRITE,
                             MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (file==MAP_FAILED) error("proof and appendix");
    memcpy(file,bs.ptr,bs.len);
    memcpy(file+bs.len,suffix,size);
    if (mprotect(file,bs.len+size,PROT_READ)) error("read-only proof and appendix");
#ifdef HT_SHEET
    // Only the goals descriptor is an input. Reserve all other descriptors
    // and the worst-case declaration scratch in one mapping.
    size_t descriptors=(count+6)*sizeof(struct input);
    if (bs.len>SIZE_MAX-descriptors) return 111;
    struct input *files=mmap(NULL,descriptors+bs.len,PROT_READ|PROT_WRITE,
                             MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
    if (files==MAP_FAILED) error("descriptors and declaration scratch");
#else
    struct input *files=calloc(count+5,sizeof(*files));
    if (!files) error("descriptors");
    files[1]=(struct input){file+bs.len-1,size+1};
    files[2]=octets(rows[0]);
    for (size_t j=0; j<3; ++j) files[3+j]=octets(ht_standard[j]);
    for (size_t j=1; j<count; ++j) files[5+j]=octets(rows[j]);
#endif
    files[0]=gs;
    size_t bytes=mib<<20;
    unsigned char *arena=mmap(NULL,bytes,PROT_READ|PROT_WRITE,
                              MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
    if (arena==MAP_FAILED) error("goals arena");
    front=(struct call){.files=files,.count=count+4+HT_EXTRA,.arena=arena,.end=arena+bytes,
                        .table=program,.ticks=ticks};
#ifdef HT_SHEET
    front.proof_length=bs.len;
    front.avx=__builtin_cpu_supports("avx") && !getenv("HT_SCALAR");
#endif
    struct file_result result={0};
#ifdef HT_RESERVE
    int status=arena_check(file,bs.len+size,huge,rows,count,&result);
#else
    const char *absent[]={NULL};
    int status=ht_file_check(file,bs.len+size,huge,rows[0],rows+1,count-1,absent,&result);
#endif
    if (!called) return status ? status : 100;
    if (status || answer.accepted!=1 || !answer.code) {
        if (result.claims)
            fprintf(stderr,"proof or appendix rejected after %" PRIu64 " claims\n",result.claims);
#ifdef HT_TASK_LIMITS
        if (result.diagnosis[0]) {
            fprintf(stderr,"diagnosis: %s\n",result.diagnosis);
            if (result.retry_large)
                fputs("try make holtrace-goals-large and build/holtrace-goals-large with the same arguments\n",stderr);
            return status ? status : 100;
        }
#endif
        if (!result.claims) {
            if (explain) diagnose(front.files,front.count,arena,arena+bytes,program,ticks);
            else fprintf(stderr,"rejected before the first proof claim (try --diagnose)\n");
        }
        return status ? status : 100;
    }
    return report(answer.code,expect,expected);
}
