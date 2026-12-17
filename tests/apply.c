/* Exercise both dictionaries with fresh objects, then duplicates at capacity. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
extern uint64_t ht_node(struct record *, uint64_t, uint64_t, uint64_t *,
                        uint64_t, uint64_t, uint64_t);
extern uint64_t ht_apply(const struct record *, uint64_t, uint64_t, uint64_t,
                         struct record *, uint64_t, uint64_t, uint64_t *);

static uint64_t ref(uint64_t term, uint64_t type) {
    return (term<<32) | type;
}

int main(void) {
    struct record types[3], terms[3];
    uint64_t *th = calloc(1u<<24, sizeof(*th));
    uint64_t *heads = calloc(1u<<24, sizeof(*heads));
    assert(th && heads);
    assert(ht_node(types,0,3,th,0,0,0) == 1);  /* Bool */
    assert(ht_node(types,1,3,th,0,0,1) == 2);  /* Ind */
    assert(ht_node(types,2,3,th,2,1,2) == 3);  /* Bool -> Ind */
    assert(ht_node(terms,0,3,heads,0,1,3) == 1); /* f */
    assert(ht_node(terms,1,3,heads,0,2,1) == 2); /* x */
    const uint64_t f = ref(1,3), x = ref(2,1), fx = ref(3,2);
    size_t page = sysconf(_SC_PAGESIZE);
    void *guard = mmap(NULL,page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(guard != MAP_FAILED);
    /* Ill-typed cases must never load the term dictionary. */
    assert(!ht_apply(types,x,x,1,guard,2,3,guard));
    assert(!ht_apply(types,f,f,2,guard,2,3,guard));
    assert(!ht_apply(types,f,x,1,guard,2,3,guard));
    /* Valid application but no room to insert. */
    assert(!ht_apply(types,f,x,2,terms,2,2,heads));
    assert(ht_apply(types,f,x,2,terms,2,3,heads) == 3);
    assert(terms[2].key == ((UINT64_C(2)<<62) | (UINT64_C(1)<<31) | 2));
    assert(ht_apply(types,f,x,2,terms,3,3,heads) == 3);
    assert(!ht_apply(types,f,fx,2,terms,3,3,heads));
    assert(ht_node(terms,3,3,heads,2,1,2) == 3);
    assert(!munmap(guard,page));
    free(heads);
    free(th);
    puts("PASS: typed interning, incorrect function, domain, range, capacity and duplicate");
}
