/* Compare page backing without changing the interner or projection.
   A separate mapping with guard pages keeps smaps accounting local. */
#include <sys/mman.h>

enum { PAGE_ALIGN = 2 << 20, HEAD_BYTES = 8 << 24 };
struct table {
    void *base;
    u64 *heads;
    const char *mode;
};
static struct table new_table(void) {
    const char *mode = getenv("HT_TABLE_PAGES");
    if (!mode) return (struct table){NULL, alloc(1 << 24, 8), NULL};
    size_t bytes = HEAD_BYTES+2*PAGE_ALIGN;
    void *base = mmap(NULL,bytes,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base == MAP_FAILED) { perror("mmap"); exit(111); }
    uintptr_t addr = ((uintptr_t)base+PAGE_ALIGN) & ~(uintptr_t)(PAGE_ALIGN-1);
    void *p = (void *)addr;
    if (mprotect(p,HEAD_BYTES,PROT_READ|PROT_WRITE)) { perror("mprotect"); exit(111); }
    int advice;
    if (!strcmp(mode,"base")) advice = MADV_NOHUGEPAGE;
    else if (!strcmp(mode,"huge")) advice = MADV_HUGEPAGE;
    else if (!strcmp(mode,"default")) advice = MADV_NORMAL;
    else exit(2);
    if (madvise(p,HEAD_BYTES,advice)) { perror("madvise"); exit(111); }
    return (struct table){base, p, mode};
}

static void end_table(struct table table, const char *phase, double seconds, long faults) {
    if (!table.mode) { free(table.heads); return; }
    FILE *f = fopen("/proc/self/smaps","r");
    assert(f);
    char line[512];
    int found = 0;
    long kb = -1;
    while (fgets(line,sizeof(line),f)) {
        uintptr_t a,b;
        if (sscanf(line,"%"SCNxPTR"-%"SCNxPTR,&a,&b)==2)
            found = (a==(uintptr_t)table.heads && b-a==HEAD_BYTES);
        if (found && sscanf(line,"AnonHugePages: %ld kB",&kb)==1) break;
    }
    assert(!fclose(f) && kb>=0);
    fprintf(stderr,"table %s %s %.9f %ld %ld\n",phase,table.mode,seconds,faults,kb);
    assert(!munmap(table.base,HEAD_BYTES+2*PAGE_ALIGN));
}

static long minor_faults(void) {
    struct rusage r;
    assert(!getrusage(RUSAGE_SELF,&r));
    return r.ru_minflt;
}
