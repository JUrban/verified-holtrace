/* Development adapter. Its goal vectors come from HOL Light.
   The trace proposes names for the manifest, with no supplied proofs. */
#include "typed.h"
#include "typed-goals.h"
#ifdef HT_FRAMER_TASK
#include "framer-goal.h"
#endif
#ifdef HT_MULTI
#include "multi-goal.h"
#endif
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef HT_SAMPLE
#include "typed-sample.h"
#else
#define sampling(x) ((void)0)
#endif

#ifdef HT_FILE_TASK
#include "file_task.h"
#else
struct vector { const uint16_t *words; uint64_t count; };
#include "anchors.h"
#endif
#ifdef HT_MACHINE_TASK
#include "machine-vectors.h"
#endif
struct context {
    struct ht_exports ext;
    struct vector goal;
    uint64_t *symbols;
    const struct ht_pin *next;
    uint64_t remaining, fresh, tag;
    struct vector eta, choice, infinity;
    struct ht_operator *ops;
    uint64_t nops, marker;
    struct ht_bijection *pairs;
    uint64_t limit;
    const struct vector *anchor;
    uint64_t required;
};
#define CHECK(field, offset) _Static_assert(offsetof(struct context,field)==offset,#field)
CHECK(goal,HT_GOAL);
CHECK(symbols,HT_SYMBOLS);
CHECK(next,HT_NEXT_PIN);
CHECK(remaining,HT_REMAINING);
CHECK(fresh,HT_FRESH);
CHECK(tag,HT_LAST_TAG);
CHECK(eta,HT_ETA);
CHECK(choice,HT_SELECT);
CHECK(infinity,HT_INFINITY);
CHECK(ops,HT_OPS);
CHECK(nops,HT_NOPS);
CHECK(marker,HT_TYPE_MARKER);
CHECK(pairs,HT_BIJECTIONS);
CHECK(limit,HT_OP_LIMIT);
CHECK(anchor,HT_ANCHOR);
CHECK(required,HT_REQUIRED);
_Static_assert(sizeof(struct vector)==16,"anchor stride");
_Static_assert(sizeof(struct context)==HT_PINNED_SIZE,"typed context");

#ifdef HT_ARCHIVE_DUMP
#include "../benchmark/archive.h"
#endif

extern const uint8_t ht_class_data[512];
extern uint64_t ht_cached(const uint8_t *,uint64_t,struct context *);

#ifdef HT_PAGE_OPTION
static int request_huge_pages;
#elif defined HT_THP
#define request_huge_pages 1
#else
#define request_huge_pages 0
#endif

static void memory_error(const char *operation, size_t bytes) {
    fprintf(stderr,"holtrace: %s failed for %zu bytes: %s\n",
            operation,bytes,strerror(errno));
    exit(111);
}

static void *allocate(size_t n, size_t width) {
    if (!width || n>SIZE_MAX/width) {
        fprintf(stderr,"holtrace: invalid allocation of %zu x %zu bytes\n",n,width);
        exit(111);
    }
    size_t bytes=n*width;
    if (bytes >= (1u<<27)) {
        /* These tables are sparse. Ask Linux for zero-filled address
           space without reserving swap for every possible entry. */
        void *pages=mmap(NULL,bytes,PROT_READ|PROT_WRITE,
                         MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
        if (pages==MAP_FAILED) memory_error("mmap for checker tables",bytes);
        if (request_huge_pages && madvise(pages,bytes,MADV_HUGEPAGE))
            memory_error("madvise(MADV_HUGEPAGE)",bytes);
        return pages;
    }
    void *p=calloc(n,width);
    if (!p) memory_error("calloc",bytes);
    return p;
}

#ifdef HT_WIDE
enum { bucket_bits=28 };
#else
enum { bucket_bits=24 };
#endif

static struct ht_pool pool(size_t n) {
    return (struct ht_pool){
        allocate(n,sizeof(struct ht_record)),0,n,allocate(1u<<bucket_bits,sizeof(uint64_t))
    };
}

static struct ht_slots slots(size_t n) {
    return (struct ht_slots){allocate(n,sizeof(uint64_t)),0,n};
}

#ifdef HT_FILE_TASK
static size_t max_rows, max_ops;
#else
enum { max_rows=8192, max_ops=128 };
#endif
static const uint8_t *skip_index(const uint8_t *p, const uint8_t *q) {
    if (p<q && ht_class_data[256+*p]) return p+1;
    if (p<q && *p=='-') ++p;
    while (p<q && ht_class_data[*p]<32) ++p;
    if (p<q && *p==' ') ++p;
    return p;
}

#ifdef HT_HINT_SCAN
#include "hint_scan.h"
#endif

static int hints(struct context *ctx, const uint8_t *p, const uint8_t *end) {
#ifdef HT_HINT_SCAN
    if (p<end && end[-1]!='\n') return 0;
#endif
    struct ht_pin *rows=allocate(max_rows,sizeof(*rows));
    size_t n=0;
    while (p<end) {
        const uint8_t *q=memchr(p,'\n',end-p);
        if (!q) return 0;
        if (*p=='C') {
            if (n==max_rows) return 0;
            const uint8_t *name=skip_index(p+1,q);
            rows[n++]=(struct ht_pin){.name=name,.size=q-name};
        } else if (*p=='A') {
            if (n+2>max_rows) return 0;
            const uint8_t *r=p+1;
            for (int i=0;i<3;i++) r=skip_index(r,q);
            if (r==q || *r!=']') return 0;
            for (int i=0;i<3;i++) {
                const uint8_t *name=r+1;
                r=memchr(name,']',q-name);
                if (!r) return 0;
                if (i) rows[n++]=(struct ht_pin){.name=name,.size=r-name};
            }
        }
#ifdef HT_HINT_SCAN
        p=next_declaration(q+1,end);
#else
        p=q+1;
#endif
    }
    ctx->next=rows;
    ctx->remaining=n;
    return 1;
}

#define VECTOR(x) ((struct vector){x,sizeof(x)/sizeof(*x)})
#ifdef HT_TASK_LIMITS
extern void ht_report_limit(const struct ht_inst *, uint64_t, const uint8_t *,
                            size_t, const struct ht_pin *, struct file_result *);
#endif
#ifdef HT_FILE_TASK
const struct vector ht_standard[3]={VECTOR(ht_eta),VECTOR(ht_select),VECTOR(ht_infinity)};

int ht_file_check(const uint8_t *data, size_t size, int huge,
                  struct vector goal, const struct vector *pins, size_t count,
                  const char *const *absent, struct file_result *result) {
    request_huge_pages=huge;
    if (!size || data[size-1]!='\n') {
        fprintf(stderr,"rejected: expected a nonempty trace ending in LF\n");
        return 100;
    }
    /* Each C contributes one name, each A two names and one type.
       Allow a row even for the empty manifest, and a slot for ind. */
    max_rows=max_ops=1;
    const uint8_t *end=data+size;
    for (const uint8_t *p=data;p<end;) {
        if (*p=='C') ++max_rows;
        if (*p=='A') { max_rows+=2; ++max_ops; }
        p=next_declaration((const uint8_t *)memchr(p,'\n',end-p)+1,end);
    }
#else
int main(int argc, char **argv) {
#ifdef HT_PAGE_OPTION
    if (argc==4 && !strcmp(argv[1],"--huge-pages")) {
        request_huge_pages=1;
        ++argv;
        --argc;
    }
#endif
    if (argc!=3) return 111;
    struct vector goal;
    if (!strcmp(argv[1],"box")) goal=VECTOR(ht_box);
    else if (!strcmp(argv[1],"prime")) goal=VECTOR(ht_prime);
#ifdef HT_MACHINE_TASK
    else if (!strcmp(argv[1],"machine")) goal=ht_machine_goal;
#endif
#ifdef HT_FRAMER_TASK
    else if (!strcmp(argv[1],"framer")) goal=VECTOR(ht_framer);
#endif
#ifdef HT_MULTI
    else if (!strcmp(argv[1],"multi")) goal=VECTOR(ht_multi);
#endif
    else if (!strcmp(argv[1],"anchors")) goal=ht_required[25];
    else if (!strcmp(argv[1],"fermat")) goal=VECTOR(ht_fermat);
    else return 111;
    int fd=open(argv[2],O_RDONLY);
    struct stat st;
    if (fd<0 || fstat(fd,&st) || !S_ISREG(st.st_mode)) return 111;
    if (!st.st_size) return 100;
    size_t size=st.st_size;
    const uint8_t *data=mmap(NULL,size,PROT_READ,MAP_PRIVATE,fd,0);
    if (data==MAP_FAILED) memory_error("mmap for input",size);
    if (close(fd)) return 111;
#endif
    size_t n=size>=(1u<<29)?1u<<29:size+1;
    unsigned width=12;
#ifdef HT_ADAPT
    /* One bucket per 16 input bytes, rounded up to a power of two.
       Use the file length even when the wire-slot count n has saturated.
       Keep the same full head reservation for the machine contract. */
    while (width<bucket_bits && size>(16ull<<width)) ++width;
    size_t cap=n+(((1u<<width)-1-n)&((1u<<bucket_bits)-1));
    if (width==bucket_bits && size>=(1u<<29)) cap=(1u<<29)-1;
#else
    while (width<bucket_bits && n>((bucket_bits==28 ? 8ull : 16ull)<<width)) ++width;
    size_t cap=n+(((1u<<width)-1-n)&((1u<<bucket_bits)-1));
    if (bucket_bits==28 && size>=(1u<<29)) cap=(1u<<29)-1;
#endif
    /* Symbols, types and theorem labels have much smaller populations
       than the two term stores on the joined traces. */
    size_t small=bucket_bits==28 && cap>0xffffff ? 0xffffff : cap;
    struct ht_claims s={
        .rules.decl={pool(small),pool(small),pool(cap),slots(n),slots(n),
#ifdef HT_STARTUP
                     NULL},
#else
                     ht_class_data},
#endif
        .cells=allocate(n,sizeof(uint64_t)),.room=n,
        .ends=allocate(n+1,sizeof(uint64_t)),.limit=n
    };
#ifndef HT_STARTUP
    /* Bool and the private Ind leaf both hash to bucket zero. Their
       physical IDs are 1 and 2. Neither has a wire slot yet. */
    struct ht_pool *types=&s.rules.decl.types;
    types->records[1]=(struct ht_record){1,1};
    types->heads[0]=types->used=2;
#endif
#ifdef HT_FILE_TASK
    /* Include the prospective slot in the disjoint operator region. */
    struct ht_operator *ops=allocate(max_ops+1,sizeof(*ops));
    ++ops;
#else
    struct ht_operator *ops=allocate(max_ops,sizeof(*ops));
#endif
#ifndef HT_STARTUP
    ops[max_ops-1]=(struct ht_operator){(const uint8_t *)"ind",3,0,1};
#endif
    struct ht_bijection *pairs=allocate(max_ops,sizeof(*pairs));
    struct context ctx={
        .ext.checker={.core=s,.projection={
            pool(cap),allocate(cap+1,sizeof(uint32_t)),allocate(cap+1,sizeof(uint32_t)),
            0,s.rules.decl.terms.records,64*cap
        },.ids=allocate(n,sizeof(uint64_t)),.capacity=n},
        .ext.labels=pool(small),.ext.exports=allocate(cap+1,sizeof(uint64_t)),
        .goal=goal,.symbols=allocate(cap+1,sizeof(uint64_t)),
        .ops=ops+max_ops-1,
#ifndef HT_STARTUP
        .nops=1,.marker=2,
#endif
        .pairs=pairs+max_ops,.limit=max_ops
    };
#ifdef HT_FILE_TASK
    ctx.eta=ht_standard[0];
    ctx.choice=ht_standard[1];
    ctx.infinity=ht_standard[2];
    ctx.anchor=pins;
    ctx.required=count;
    if (!hints(&ctx,data,end)) {
        fprintf(stderr,"rejected: malformed declaration names (C or A)\n");
        return 100;
    }
    /* Short prefixes may end before a symbol in an unused axiom is
       defined. Never silently accept a definition for such a symbol. */
    for (;*absent;++absent) {
        size_t len=strlen(*absent);
        for (size_t i=0;i<ctx.remaining;i++) {
            if (ctx.next[i].size==len && !memcmp(ctx.next[i].name,*absent,len)) {
                fprintf(stderr,"missing pin for axiom dependency %s\n",*absent);
                return 2;
            }
        }
    }
    uint64_t accepted=ht_cached(data,size,&ctx);
    result->claims=ctx.ext.checker.core.rules.nthms;
    result->required=ctx.required;
#ifdef HT_TASK_LIMITS
    if (accepted!=1)
        ht_report_limit(&ctx.ext.checker,ctx.tag,data,size,ctx.remaining ? ctx.next : NULL,result);
#endif
    return accepted==1 ? 0 : 100;
#else
    if (goal.words!=ht_box) {
        ctx.eta=VECTOR(ht_eta);
        ctx.choice=VECTOR(ht_select);
        ctx.infinity=VECTOR(ht_infinity);
    }
    if (goal.words==ht_fermat || goal.words==ht_required[25].words) {
        ctx.anchor=ht_required;
        ctx.required=sizeof(ht_required)/sizeof(*ht_required);
    }
#ifdef HT_MACHINE_TASK
    if (goal.words==ht_machine_goal.words) {
        ctx.anchor=ht_machine_pins;
        ctx.required=sizeof(ht_machine_pins)/sizeof(*ht_machine_pins);
    }
#endif
    if (!hints(&ctx,data,data+size)) return 100;
    sampling(1);
    uint64_t accepted=ht_cached(data,size,&ctx);
    sampling(0);
#ifdef HT_SAMPLE
    if (getenv("HT_CHAINS")) {
        const struct ht_declarations *d=&ctx.ext.checker.core.rules.decl;
        chains("names",&d->names,bucket_bits);
        chains("types",&d->types,bucket_bits);
        chains("terms",&d->terms,bucket_bits);
        chains("projection",&ctx.ext.checker.projection.pool,bucket_bits);
        chains("labels",&ctx.ext.labels,bucket_bits);
        projection_origins(&ctx.ext.checker.projection,d->terms.used);
    }
    if (accepted!=1 || getenv("HT_STATS")) {
#else
    if (accepted!=1) {
#endif
        if (getenv("HT_STATS")) {
            fprintf(stderr,"required=%lu\n",ctx.required);
            const struct ht_rules *r=&ctx.ext.checker.core.rules;
            fprintf(stderr,"names=%lu types=%lu nodes=%lu projected=%lu cache=%lu fuel_used=%lu\n",
                    r->decl.names.used,r->decl.types.used,r->decl.terms.used,
                    ctx.ext.checker.projection.pool.used,ctx.ext.checker.projection.filled,
                    64*cap-ctx.ext.checker.projection.fuel);
            fprintf(stderr,"tag=%lu tys=%lu terms=%lu claims=%lu pending=%lu fresh=%lu ops=%lu remaining=%lu\n",
                    ctx.tag,r->decl.tys.used,r->decl.tms.used,r->nthms,r->pending,ctx.fresh,ctx.nops,ctx.remaining);
        }
        if (accepted!=1) return 100;
    }
#ifdef HT_ARCHIVE_DUMP
    dump_archive(&ctx.ext.checker);
#endif
#ifdef HT_MACHINE_TASK
    if (goal.words==ht_machine_goal.words) {
        if (printf("accepted machine statement with %zu declaration checks\n",
                   sizeof(ht_machine_pins)/sizeof(*ht_machine_pins))<0 || fflush(stdout)) return 111;
        return 0;
    }
#endif
    const char *context=ctx.anchor ? "with 26 declaration checks" : "in trace context";
    if (printf("accepted %s statement %s\n",argv[1],context)<0 || fflush(stdout)) return 111;
    return 0;
#endif
}
