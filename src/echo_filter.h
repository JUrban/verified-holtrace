/* Linux x86-64, single-threaded search only. Install after mapping
   the two files and closing their descriptors, before inspecting any
   input byte. The only remaining descriptors are the two handles
   for stdout and stderr, both pointing to the same pipe writer. */
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>

static int restrict_search(void) {
#define LOAD(field) BPF_STMT(BPF_LD|BPF_W|BPF_ABS,offsetof(struct seccomp_data,field))
#define STOP BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_KILL_PROCESS)
#define REQUIRE(k) BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K,k,1,0), STOP
#define ALLOW(k) BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K,k,0,1), BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_ALLOW)
    /* Skip the six instructions testing the fd if the number differs. */
#define PIPE_ONLY(nr) BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K,nr,0,6), \
                      LOAD(args[0]), ALLOW(1), ALLOW(2), STOP
    static struct sock_filter rules[] = {
        LOAD(arch), REQUIRE(AUDIT_ARCH_X86_64),
        LOAD(nr),
        ALLOW(SYS_exit), ALLOW(SYS_exit_group), ALLOW(SYS_rt_sigreturn),
        ALLOW(SYS_brk), ALLOW(SYS_munmap), ALLOW(SYS_mremap),
        ALLOW(SYS_madvise), ALLOW(SYS_futex),
        PIPE_ONLY(SYS_write), PIPE_ONLY(SYS_writev), PIPE_ONLY(SYS_close),
        /* All remaining calls must be private anonymous heap allocations.
           The kernel consumes these flags and fds as 32-bit quantities. */
        REQUIRE(SYS_mmap),
        LOAD(args[2]), REQUIRE(PROT_READ | PROT_WRITE),
        LOAD(args[3]), REQUIRE(MAP_PRIVATE | MAP_ANONYMOUS),
        BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_ALLOW)
    };
#undef PIPE_ONLY
#undef ALLOW
#undef REQUIRE
#undef STOP
#undef LOAD
    struct sock_fprog filter = {sizeof(rules)/sizeof(*rules), rules};
    if (prctl(PR_SET_NO_NEW_PRIVS,1L,0L,0L,0L)) return -1;
    return prctl(PR_SET_SECCOMP,SECCOMP_MODE_FILTER,&filter,0L,0L);
}
