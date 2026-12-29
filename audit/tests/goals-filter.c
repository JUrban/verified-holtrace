/* Link instead of the C++ proposer, with the production search startup.
   The first goal byte selects a single operation at parser entry.
   Reaching the ordinary no-proposal return is observable as exit 100. */
#include "file_task.h"
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

const struct vector *ht_echo_propose(const uint8_t *gs, size_t g,
        const uint8_t *bs, size_t b, size_t *count, const char **suffix, size_t *size) {
    (void)g; (void)bs; (void)b; (void)count; (void)suffix; (void)size;
    int flags=MAP_PRIVATE | MAP_ANONYMOUS;
    int rw=PROT_READ | PROT_WRITE;
    switch (*gs) {
    case 'a': {
        void *p=mmap(NULL,4096,rw,flags,-1,0);
        if (p==MAP_FAILED || munmap(p,4096) ||
            write(1,"pipe",4)!=4 || write(2," output",7)!=7) _exit(1);
        break;
    }
    case 'p': syscall(SYS_getpid); break;
    case 'o': open("/dev/null",O_RDONLY); break;
    case 'w': (void)syscall(SYS_write,3,"x",1); break;
    case 'm': mmap(NULL,4096,rw,MAP_SHARED | MAP_ANONYMOUS,-1,0); break;
    case 'r': mmap(NULL,4096,PROT_READ,flags,-1,0); break;
    default: _exit(2);
    }
    return NULL;
}
