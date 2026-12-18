/* Development adapter. Input, memory preparation and reporting are
   outside the x86 call contract. */
#ifdef HT_EXPORTS_DRIVER
#include "exports.h"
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
};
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
static struct ht_pool pool(size_t n) {
    return (struct ht_pool){
        allocate(n,sizeof(struct ht_record)),0,n,allocate(1u<<24,sizeof(uint64_t))
    };
}
static struct ht_slots slots(size_t n) {
    return (struct ht_slots){allocate(n,sizeof(uint64_t)),0,n};
}

#ifdef HT_EXPECT_DRIVER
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
int main(void) {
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
    struct ht_claims s={
        .rules.decl={pool(n),pool(n),pool(n),slots(n),slots(n),ht_class_data},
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
        pool(n),allocate(n+1,sizeof(uint32_t)),allocate(n+1,sizeof(uint32_t)),
        0,s.rules.decl.terms.records,64*n
    }};
#ifdef HT_EXPORTS_DRIVER
    struct ht_exports ext={
        .checker=ctx,.labels=pool(n),.exports=allocate(n+1,sizeof(uint64_t))
    };
#ifdef HT_EXPECT_DRIVER
    struct ht_expected expected={ext,tokens,bytes/2};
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
#ifdef HT_EXPECT_DRIVER
    if (puts("accepted supplied goal")<0 || fflush(stdout)) return 111;
#else
    if (puts("accepted |- (\\p:bool. p) p = p")<0 || fflush(stdout)) return 111;
#endif
    return 0;
}
