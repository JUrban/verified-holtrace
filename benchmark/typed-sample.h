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
