/* Allocation-only C control. The original vector code still computes
   each size, clears every grown range and checks every access. Once a
   vector exceeds a small allocation, reserve address space for growth
   and let Linux populate physical pages as the checker touches them. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define START_RESERVE ((size_t)1 << 24)
#define MAX_VECTOR ((size_t)1 << 35)

static void vector_release(void *old, size_t bytes) {
    if (bytes < START_RESERVE) free(old);
    else if (munmap(old, MAX_VECTOR)) abort();
}

static void *vector_grow(void *old, size_t used, size_t want) {
    if (want < used || want > MAX_VECTOR) abort();
    if (want < START_RESERVE) return realloc(old, want);
    if (used >= START_RESERVE) return old;
    void *p = mmap(NULL, MAX_VECTOR, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED || madvise(p, MAX_VECTOR, MADV_HUGEPAGE)) abort();
    if (used) memcpy(p, old, used);
    free(old);
    return p;
}
