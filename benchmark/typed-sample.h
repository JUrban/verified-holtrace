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
