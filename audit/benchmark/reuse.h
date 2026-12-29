/* Diagnostic for the unique named declarations of pruned Fermat only.
   Recycle the exact-key dictionary. The named DAG for later projection
   keeps its original IDs. This program supplies no proof result. */
struct key_cell {
    uint64_t key;
    uint32_t logical, next;
};
static struct key_cell *chain;
static uint32_t *head, mask, capacity;
static const uint32_t *slot;
static size_t count;
static uint64_t probes, unlinks;
struct ht_record *reuse_base;

static void reuse_init(struct ht_record *base) {
    const char *bits=getenv("HT_REUSE");
    if (!bits) return;
    if (strcmp(bits,"23") && strcmp(bits,"25") &&
        strcmp(bits,"28") && strcmp(bits,"29")) exit(111);
    int fd=open("build/pruned.slots",O_RDONLY);
    struct stat st;
    if (fd<0 || fstat(fd,&st) || st.st_size!=850425280) exit(111);
    const uint32_t *map=mmap(NULL,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
    if (close(fd) || map==MAP_FAILED || *map!=7384673) exit(111);
    capacity=*map;
    slot=map+1;
    count=st.st_size/sizeof(*map)-1;
    mask=(1u<<atoi(bits))-1;
    head=allocate(mask+1,sizeof(*head));
    chain=allocate(capacity+1,sizeof(*chain));
    reuse_base=base;
}

static inline uint32_t index_of(uint64_t key) {
    return (key*UINT64_C(0x61c88647)>>32) & mask;
}

/* The offline assignment delays each eviction until its slot is needed.
   Always unlink before overwriting, including a non-head collision.
   The experiment aborts on a hit, since this input has no repeats. */
uint64_t reuse_insert(struct ht_record *records, size_t used, size_t cap, uint64_t key) {
    if (used>=cap || used>=count) return 0;
    uint32_t i=slot[used];
    if (!i || i>capacity) return 0;
    struct key_cell *cell=chain+i;
    if (cell->logical) {
        uint32_t *p=head+index_of(cell->key);
        while (*p!=i) {
            if (!*p) return 0;
            ++unlinks;
            p=&chain[*p].next;
        }
        *p=cell->next;
    }
    uint32_t *p=head+index_of(key);
    for (uint32_t j=*p;j;j=chain[j].next) {
        ++probes;
        if (chain[j].key==key) return 0;
    }
    *cell=(struct key_cell){key,used+1,*p};
    *p=i;
    records[used]=(struct ht_record){key,0};
    return used+1;
}

static void reuse_done(size_t used, int full) {
    if (full && reuse_base && used!=count) exit(111);
    printf("named=%zu slots=%u lookup_steps=%lu unlink_steps=%lu\n",
           used,capacity,probes,unlinks);
}
