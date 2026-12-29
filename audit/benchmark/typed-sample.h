/* Statistical sampling in a separate adapter build. The inference
   section must compare byte-for-byte with the timed executable. */
#include <signal.h>
#include <sys/time.h>
#include <ucontext.h>
extern const unsigned char ht_inference[];
static volatile sig_atomic_t samples[65536], outside;

static void tick(int sig, siginfo_t *info, void *u) {
    (void)sig;
    (void)info;
    const ucontext_t *ctx=u;
    uintptr_t pc=(uintptr_t)ctx->uc_mcontext.gregs[REG_RIP]-(uintptr_t)ht_inference;
    if (pc<sizeof(samples)/sizeof(*samples)) ++samples[pc];
    else ++outside;
}

static void sampling(int start) {
    if (start) {
        struct sigaction action={.sa_sigaction=tick,.sa_flags=SA_SIGINFO|SA_RESTART};
        sigemptyset(&action.sa_mask);
        if (sigaction(SIGPROF,&action,NULL)) exit(111);
    }
    const struct itimerval timer={{0,start*1000},{0,start*1000}};
    if (setitimer(ITIMER_PROF,&timer,NULL)) exit(111);
    if (!start) {
        for (size_t i=0;i<sizeof(samples)/sizeof(*samples);i++)
            if (samples[i]) fprintf(stderr,"%zu %d\n",i,samples[i]);
        fprintf(stderr,"outside %d\n",outside);
    }
}

/* Run only after sampling has stopped. Check bucket membership and
   strictly descending links while counting every chain, including
   empty buckets. A chain of length k needed k*(k-1)/2 unsuccessful
   probes just for its k insertions. Duplicate lookups cost extra. */
#ifdef HT_NEAR_PROFILE
/* The locality build packs a residue mask with the head, counts
   links in eight-byte words and bypasses buckets for some projections. */
static void chains(const char *name, const struct ht_pool *pool, unsigned bits) {
    const uint64_t mask=pool->capacity & ((1ULL<<bits)-1);
    const int projected=!strcmp(name,"projection"), terms=!strcmp(name,"terms");
    uint64_t hist[65]={0}, longest=0, seen=0, probes=0, repeats=0;
    if ((mask & (mask+1)) || pool->used > pool->capacity) exit(111);
    for (uint64_t b=0;b<=mask;b++) {
        uint64_t len=0, last=pool->used+1, bucket=pool->heads[b];
        uint32_t filter=0;
        for (uint64_t link=(uint32_t)bucket;link;) {
            uint64_t i=link/2;
            if ((link & 1) || i>=last) exit(111);
            const struct ht_record *rec=pool->records+i-1;
            uint64_t key=rec->key, h=key*0x61c3c031ULL>>36;
            if (projected || (terms && (key>>63))) {
                uint64_t x=(key>>31)&0x7fffffff, y=key&0x7fffffff;
                h=(x>y ? x : y)+(h&1023);
            }
            if ((h&mask)!=b) exit(111);
            uint32_t bit=1u<<(key&31);
            repeats+=!!(filter&bit);
            filter|=bit;
            last=i;
            link=rec->prev;
            probes+=len++;
        }
        if (filter!=(bucket>>32)) exit(111);
        seen+=len;
        if (len>longest) longest=len;
        ++hist[len<64 ? len : 64];
    }
    if (seen>pool->used || (!projected && seen!=pool->used)) exit(111);
    fprintf(stderr,"%s_repeated_bit=%lu\n",name,repeats);
    fprintf(stderr,"pool %s %lu %lu %lu %lu",name,mask+1,seen,longest,probes);
    for (unsigned i=0;i<=64 && i<=longest;i++) fprintf(stderr," %lu",hist[i]);
    fputc('\n',stderr);
}
#else
static void chains(const char *name, const struct ht_pool *pool, unsigned bits) {
    const uint64_t mask=pool->capacity & ((1ULL<<bits)-1);
    uint64_t hist[65]={0}, longest=0, seen=0, probes=0;
    if ((mask & (mask+1)) || pool->used > pool->capacity) exit(111);
    for (uint64_t b=0;b<=mask;b++) {
        uint64_t len=0, last=pool->used+1;
        for (uint64_t i=pool->heads[b];i;) {
            if (i>=last) exit(111);
            const struct ht_record *rec=pool->records+i-1;
            if (((rec->key*0x61c88647ULL>>32)&mask)!=b) exit(111);
            last=i;
            i=rec->prev;
            probes+=len++;
        }
        seen+=len;
        if (len>longest) longest=len;
        ++hist[len<64 ? len : 64];
    }
    if (seen!=pool->used) exit(111);
    fprintf(stderr,"pool %s %lu %lu %lu %lu",name,mask+1,seen,longest,probes);
    for (unsigned i=0;i<=64 && i<=longest;i++) fprintf(stderr," %lu",hist[i]);
    fputc('\n',stderr);
}
#endif

/* Classify the projected DAG in insertion order. A bound index can
   occur in a node with no lambda, so check both tags. For each eligible
   projection, also check that the cache supplies a unique named origin
   and that its key is exactly the expected name, primitive or application.
   The high bit of this private byte marks a claimed origin. */
static void projection_origins(const struct ht_projection *p, uint64_t named) {
    const uint64_t used=p->pool.used, mask=0x7fffffff;
    enum { BOUND=1, LAMBDA=2, SEEN=128 };
    uint8_t *kind=calloc(used+1,1);
    uint64_t hist[4]={0}, form[3]={0}, eligible=0, spare=0;
#ifdef HT_NEAR_PROFILE
    uint64_t excluded[32]={0};
#endif
    if (!kind || p->filled>named) exit(111);
    for (uint64_t i=1;i<=used;i++) {
        uint64_t key=p->pool.records[i-1].key;
        uint64_t tag=key>>62, a=(key>>31)&mask, b=key&mask;
        if (tag==0) {
            if (a==0) kind[i]=BOUND;
            else if (a>p->filled || b!=0) exit(111);
        } else if (tag==2) {
            if (!a || !b || a>=i || b>=i) exit(111);
            kind[i]=kind[a]|kind[b];
        } else if (tag==3) {
            if (!b || b>=i) exit(111);
            kind[i]=LAMBDA|kind[b];
        }
        ++hist[kind[i]];
        if (kind[i]==0) {
            ++form[tag];
            if (!(p->masks[i]>>31)) ++spare;
#ifdef HT_NEAR_PROFILE
            /* Plain nodes contain no lambda marker. Their masks give
               the free-variable collisions for every possible bit. */
            for (uint32_t m=p->masks[i];m;m&=m-1)
                ++excluded[__builtin_ctz(m)];
#endif
        }
    }
    for (uint64_t i=1;i<=p->filled;i++) {
        uint64_t key=p->named[i-1].key, j=p->cache[i];
        uint64_t tag=key>>62, a=(key>>31)&mask, b=key&mask;
        if (!j || j>used || (kind[j]&BOUND && !(kind[j]&LAMBDA))) exit(111);
        if (tag==3) {
            if (!(kind[j]&LAMBDA)) exit(111);
            continue;
        }
        if (tag==2) {
            if (!a || !b || a>=i || b>=i) exit(111);
            if ((kind[p->cache[a]]|kind[p->cache[b]])&LAMBDA) {
                if (!(kind[j]&LAMBDA)) exit(111);
                continue;
            }
            key=tag<<62 | (uint64_t)p->cache[a]<<31 | p->cache[b];
        } else if (tag==0) key=i<<31;
        if (kind[j]!=0 || p->pool.records[j-1].key!=key) exit(111);
        kind[j]=SEEN;
        ++eligible;
    }
    free(kind);
    if (eligible!=hist[0]) exit(111);
#ifdef HT_NEAR_PROFILE
    if (hist[0]-excluded[31]!=spare) exit(111);
    for (unsigned bit=0;bit<32;bit++)
        fprintf(stderr,"direct_%u=%lu\n",bit,hist[0]-excluded[bit]);
#endif
    fprintf(stderr,"plain=%lu bound_only=%lu lambda_only=%lu both=%lu\n",
            hist[0],hist[1],hist[2],hist[3]);
    fprintf(stderr,"plain_vars=%lu plain_primitives=%lu plain_apps=%lu plain_mask31_clear=%lu\n",
            form[0],form[1],form[2],spare);
}
