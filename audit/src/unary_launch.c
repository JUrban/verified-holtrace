/* Development adapter. Input, memory preparation and reporting are
   outside the x86 call contract. */
#ifdef HT_EXPORTS_DRIVER
#ifdef HT_OPAQUE
#include "opaque.h"
#ifdef HT_MIDDLE
#include "excluded-middle.h"
#include "classical.h"
#elif defined(HT_PAIR_EXISTS)
#include "pair-exists.h"
#include "classical.h"
#elif defined(HT_FLEX)
#include "basis.h"
#elif defined(HT_EXISTS_UNIQUE)
#include "exists-unique.h"
#elif defined(HT_PREX)
#include "prex.h"
#else
#include "mono.h"
#endif
#else
#include "exports.h"
#endif
#elif defined(HT_NINE)
#include "inst.h"
#else
#include "claims.h"
#endif
#include <stdio.h>
#include <stdlib.h>

#ifdef HT_EXPECT_DRIVER
struct ht_expected {
    struct ht_exports ext;
    const uint16_t *goal;
    uint64_t count;
#ifdef HT_OPAQUE
    uint64_t *symbols;
    const struct ht_pin *next;
    uint64_t remaining, fresh, tag;
    struct { const uint16_t *words; uint64_t count; } eta, choice, infinity;
#endif
};
#ifdef HT_OPAQUE
_Static_assert(offsetof(struct ht_expected,symbols)==HT_SYMBOLS,"symbols");
_Static_assert(offsetof(struct ht_expected,next)==HT_NEXT_PIN,"cursor");
_Static_assert(offsetof(struct ht_expected,remaining)==HT_REMAINING,"remaining");
_Static_assert(offsetof(struct ht_expected,fresh)==HT_FRESH,"new definition");
_Static_assert(offsetof(struct ht_expected,tag)==HT_LAST_TAG,"tag");
_Static_assert(offsetof(struct ht_expected,eta)==HT_ETA,"eta");
_Static_assert(offsetof(struct ht_expected,choice)==HT_SELECT,"choice");
_Static_assert(offsetof(struct ht_expected,infinity)==HT_INFINITY,"infinity");
_Static_assert(sizeof(struct ht_expected)==HT_OPAQUE_SIZE,"size");
#endif
_Static_assert(offsetof(struct ht_expected,goal)==352,"goal");
_Static_assert(offsetof(struct ht_expected,count)==360,"goal length");
extern uint64_t ht_cached(const unsigned char *,uint64_t,struct ht_expected *);
#elif defined(HT_EXPORTS_DRIVER)
extern uint64_t ht_cached(const unsigned char *,uint64_t,struct ht_exports *);
#elif defined(HT_NINE)
extern uint64_t ht_cached(const unsigned char *,uint64_t,struct ht_inst *);
#elif defined(HT_CACHED)
#include "project.h"
struct cached_context {
    struct ht_claims core;
    struct ht_projection projection;
};
_Static_assert(offsetof(struct cached_context,projection)==HT_CLAIMS_SIZE,"projection");
extern uint64_t ht_cached(const unsigned char *,uint64_t,struct cached_context *);
#else
extern uint64_t ht_unary(const unsigned char *,uint64_t,struct ht_claims *);
#endif
extern const unsigned char ht_class_data[512];

static void *allocate(size_t n, size_t width) {
    void *p=calloc(n,width);
    if (!p) exit(111);
    return p;
}
#ifdef HT_FLEX
#include "flex_hints.h"
#endif
/* Keep the low 24 capacity bits fixed throughout a dictionary's life.
   Select roughly one bucket per 16 bytes, bounded to 12..24 bits.
   Wrapping unsigned subtraction gives the smallest nonnegative increment
   required for that residue. n <= 2^28, so cap stays below 2^31. */
static size_t dictionary_capacity(size_t n) {
    unsigned width=12;
    while (width<24 && n>(16u<<width)) ++width;
    size_t mask=(1u<<width)-1;
    return n+((mask-n)&0xfffffffu);
}

static struct ht_pool pool(size_t n) {
    return (struct ht_pool){
        allocate(n,sizeof(struct ht_record)),0,n,allocate(1u<<28,sizeof(uint64_t))
    };
}
static struct ht_slots slots(size_t n) {
    return (struct ht_slots){allocate(n,sizeof(uint64_t)),0,n};
}

#if defined(HT_EXPECT_DRIVER) && !defined(HT_OPAQUE)
int main(int argc, char **argv) {
    if (argc!=2) return 111;
    FILE *goal=fopen(argv[1],"rb");
    if (!goal) return 111;
    const size_t max_goal=1u<<24;
    uint16_t *tokens=allocate(max_goal+1,1);
    size_t bytes=fread(tokens,1,max_goal+1,goal);
    int bad=ferror(goal) || bytes>max_goal || !feof(goal);
    if (fclose(goal) || bad) return 111;
    if (!bytes || bytes%2) return 100;
#else
#ifdef HT_OPAQUE_TEST
int main(int argc, char **argv) {
    if (argc!=2) return 111;
#else
int main(void) {
#endif
#endif
#ifdef HT_LARGE
    const size_t max_bytes=1u<<30;
#else
    const size_t max_bytes=1u<<24;
#endif
    unsigned char *data=allocate(max_bytes+1,1);
    size_t size=fread(data,1,max_bytes+1,stdin);
    if (ferror(stdin) || size>max_bytes || !feof(stdin)) return 111;
    size_t n=size+1;
#ifdef HT_LARGE
    /* Separate the byte limit from dictionary and slot limits. Each
       store checks its own capacity. Demand-zero memory is important. */
    if (n>(1u<<28)) n=1u<<28;
#endif
    /* Keep dense slot and claim arrays at the original size. The
       projection cache, export table and definition index use pool IDs. */
    const size_t cap=dictionary_capacity(n);
    struct ht_claims s={
        .rules.decl={pool(cap),pool(cap),pool(cap),slots(n),slots(n),ht_class_data},
        .cells=allocate(n,sizeof(uint64_t)),.room=n,
        .ends=allocate(n+1,sizeof(uint64_t)),.limit=n
    };
#ifdef HT_CACHED
#ifdef HT_NINE
    struct ht_inst ctx={
        .ids=allocate(n,sizeof(uint64_t)),.capacity=n,
#else
    struct cached_context ctx={
#endif
        .core=s,.projection={
        pool(cap),allocate(cap+1,sizeof(uint32_t)),allocate(cap+1,sizeof(uint32_t)),
        0,s.rules.decl.terms.records,64*cap
    }};
#ifdef HT_EXPORTS_DRIVER
    struct ht_exports ext={
        .checker=ctx,.labels=pool(cap),.exports=allocate(cap+1,sizeof(uint64_t))
    };
#ifdef HT_EXPECT_DRIVER
#ifdef HT_OPAQUE
    struct ht_expected expected={
        ext,ht_pin_goal,sizeof(ht_pin_goal)/sizeof(*ht_pin_goal),
        allocate(cap+1,sizeof(uint64_t)),ht_pins,sizeof(ht_pins)/sizeof(*ht_pins),0,0,
#if defined(HT_MIDDLE) || defined(HT_PAIR_EXISTS)
        {ht_eta,sizeof ht_eta/sizeof *ht_eta},{ht_select,sizeof ht_select/sizeof *ht_select},{0}
#else
        {0},{0},{0}
#endif
    };
#ifdef HT_FLEX
    if (!hints(&expected,data,size)) return 100;
#endif
#ifdef HT_OPAQUE_TEST
#include "pin_fixture.h"
#endif
#else
    struct ht_expected expected={ext,tokens,bytes/2};
#endif
    if (ht_cached(data,size,&expected)!=1) return 100;
#else
    if (ht_cached(data,size,&ext)!=1) return 100;
#endif
#else
    if (ht_cached(data,size,&ctx)!=1) return 100;
#endif
#else
    if (ht_unary(data,size,&s)!=1) return 100;
#endif
#ifdef HT_OPAQUE_TEST
    if (puts("accepted test goal")<0 || fflush(stdout)) return 111;
#elif defined(HT_MIDDLE)
    if (puts("accepted EXCLUDED_MIDDLE")<0 || fflush(stdout)) return 111;
#elif defined(HT_PAIR_EXISTS)
    if (puts("accepted PAIR_EXISTS_THM")<0 || fflush(stdout)) return 111;
#elif defined(HT_EXISTS_UNIQUE)
    if (puts("accepted EXISTS_UNIQUE")<0 || fflush(stdout)) return 111;
#elif defined(HT_PREX)
    if (puts("accepted pre-X goal")<0 || fflush(stdout)) return 111;
#elif defined(HT_OPAQUE)
    if (puts("accepted MONO_EXISTS")<0 || fflush(stdout)) return 111;
#elif defined(HT_EXPECT_DRIVER)
    if (puts("accepted supplied goal")<0 || fflush(stdout)) return 111;
#else
    if (puts("accepted |- (\\p:bool. p) p = p")<0 || fflush(stdout)) return 111;
#endif
    return 0;
}
