/* Exercise both dictionaries with fresh objects, then duplicates at capacity. */
#include <assert.h>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
extern uint64_t ht_node(struct record *, uint64_t, uint64_t, uint64_t *,
                        uint64_t, uint64_t, uint64_t);
extern uint64_t ht_apply(const struct record *, uint64_t, uint64_t, uint64_t,
                         struct record *, uint64_t, uint64_t, uint64_t *);

struct pair { uint64_t id, type; };
extern const unsigned char ht_class_data[512];
extern struct pair ht_comb32(const char *, uint64_t, const unsigned char *,
                             uint64_t, const uint64_t *, uint64_t, const uint64_t *,
                             const struct record *, struct record *, uint64_t,
                             uint64_t, uint64_t *);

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
    const uint64_t type_slots[] = {1,2,3}, term_slots[] = {f,x,fx};
    const char *valid[] = {"@@!", "1 0 1", "-2 -2 -1 ", "@0 !", "@@-1"};
    const char *bad[] = {"", "@", "@@", "!!!", "#@!", " @!", "@!@", "@@@", "@@!!",
                         "@@! ", "1 0 2", "@@-0", "0 0 0", "01 0 1", "1 0 1  ",
                         "1 0 G000000000000", "@0 01", "@2 !", "@@!\n"};
    struct record fresh[3];
    uint64_t *freshheads = calloc(1u<<24, sizeof(*freshheads));
    assert(freshheads);
    assert(ht_node(fresh,0,3,freshheads,0,1,3) == 1);
    assert(ht_node(fresh,1,3,freshheads,0,2,1) == 2);
    for (size_t i = 0; i < sizeof bad / sizeof *bad; ++i) {
        struct pair r = ht_comb32(bad[i],strlen(bad[i]),ht_class_data,3,type_slots,
                                  2,term_slots,types,guard,2,3,guard);
        assert(!r.id);
    }
    assert(!ht_comb32("@@!",3,ht_class_data,3,type_slots,2,term_slots,
                      types,fresh,2,2,freshheads).id);
    for (size_t i = 0; i < sizeof valid / sizeof *valid; ++i) {
        struct pair r = ht_comb32(valid[i],strlen(valid[i]),ht_class_data,3,type_slots,
                                  2,term_slots,types,fresh,i ? 3 : 2,3,freshheads);
        assert(r.id == 3 && r.type == 2 && ref(r.id,r.type) == fx);
        assert(fresh[2].key == terms[2].key);
    }
    free(freshheads);
    assert(!munmap(guard,page));
    free(heads);
    free(th);
    puts("PASS: e payloads, typed interning, incorrect function, domain, range, capacity and duplicate");
}
