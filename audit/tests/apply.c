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

extern uint64_t emit_test(uint64_t *, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t);
typedef uint64_t extend(const char *, uint64_t, const unsigned char *,
                        uint64_t, const uint64_t *, uint64_t, uint64_t *,
                        const struct record *, struct record *, uint64_t,
                        uint64_t, uint64_t *, uint64_t);
extern extend ht_extend_comb, ht_extend_abs;
struct pair { uint64_t id, type; };
extern const unsigned char ht_class_data[512];
extern struct pair ht_comb32(const char *, uint64_t, const unsigned char *,
                             uint64_t, const uint64_t *, uint64_t, const uint64_t *,
                             const struct record *, struct record *, uint64_t,
                             uint64_t, uint64_t *);
extern struct pair ht_abs32(const char *, uint64_t, const unsigned char *,
                             uint64_t, const uint64_t *, uint64_t, const uint64_t *,
                             const struct record *, struct record *, uint64_t,
                             uint64_t, uint64_t *);

static uint64_t ref(uint64_t term, uint64_t type) {
    return (term<<32) | type;
}

int main(void) {
    struct record types[8], terms[6];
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
    struct record fresh[4];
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
    /* The variable x binding the body f x yields Bool -> Ind. */
    const char *absok[] = {"!@!", "2 1 2", "-1 -2 -1 ", "!1 !", "!@-1"};
    const char *absbad[] = {"", "!", "!@", "!!!", "!@@", "!!@", "!@!!", "!@! ",
                            "!@!\n", "02 1 2", "!1 3", "!1 -0", "!1 10000000000000"};
    for (size_t i = 0; i < sizeof absbad / sizeof *absbad; ++i)
        assert(!ht_abs32(absbad[i],strlen(absbad[i]),ht_class_data,3,type_slots,
                         3,term_slots,types,guard,3,4,guard).id);
    assert(!ht_abs32("!@!",3,ht_class_data,3,type_slots,3,term_slots,
                     types,terms,3,3,heads).id);
    for (size_t i = 0; i < sizeof absok / sizeof *absok; ++i) {
        struct pair r = ht_abs32(absok[i],strlen(absok[i]),ht_class_data,3,type_slots,
                                 3,term_slots,types,terms,i ? 4 : 3,4,heads);
        assert(r.id == 4 && r.type == 3);
        assert(terms[3].key == ((UINT64_C(3)<<62) | (UINT64_C(2)<<31) | 3));
    }

    /* Even an exact type match must reject a non-variable binder. */
    assert(ht_node(types,3,8,th,2,2,1) == 4); /* Ind -> Bool */
    assert(ht_node(types,4,8,th,2,3,1) == 5); /* (Bool -> Ind) -> Bool */
    assert(ht_node(types,5,8,th,2,1,1) == 6); /* Bool -> Bool */
    assert(ht_node(types,6,8,th,2,1,6) == 7); /* equality on Bool */
    assert(ht_node(types,7,8,th,2,7,1) == 8);
    assert(ht_node(terms,4,6,heads,1,0,1) == 5);
    const uint64_t more_types[] = {1,2,3,4,5,6,7,8};
    const uint64_t more_terms[] = {f,x,fx,ref(4,3),ref(5,7)};
    const char *nonvar[] = {"3 2 1","4 3 1","7 4 1"};
    for (size_t i = 0; i < sizeof nonvar / sizeof *nonvar; ++i)
        assert(!ht_abs32(nonvar[i],strlen(nonvar[i]),ht_class_data,8,more_types,
                         5,more_terms,types,terms,5,6,guard).id);
    assert(ht_abs32("4 0 1",5,ht_class_data,8,more_types,
                     5,more_terms,types,terms,5,6,heads).id == 6);
    /* Execution order and dictionary order can diverge. */
    free(freshheads);
    freshheads = calloc(1u<<24, sizeof(*freshheads));
    assert(freshheads);
    assert(ht_node(fresh,0,4,freshheads,0,1,3) == 1);
    assert(ht_node(fresh,1,4,freshheads,0,2,1) == 2);
    uint64_t slots[6] = {f,x,0,0,0,0};
    uint64_t count = 2;
    const char *seq[] = {"@@!", "@#@", "!#@", "!$#", "!%$", "@#!"};
    for (size_t i = 0; i < 6; ++i) {
        size_t used = i < 4 ? i+2 : 6;
        struct pair r = (i >= 2 && i < 5 ? ht_abs32 : ht_comb32)
            (seq[i],3,ht_class_data,3,type_slots,used,slots,types,
             fresh,count,4,freshheads);
        assert(i == 5 ? r.id == 0 : r.id != 0);
        uint64_t next = emit_test(slots,used,r.type,6,count,r.id);
        if (i < 4) {
            assert(next == (i < 2 ? 3 : 4));
            assert(slots[used] == (i < 2 ? fx : ref(4,3)));
            count = next;
        } else {
            assert(!next);
        }
    }
    /* The same sequence with one native call per payload. */
    free(freshheads);
    freshheads = calloc(1u<<24, sizeof(*freshheads));
    assert(freshheads);
    assert(ht_node(fresh,0,4,freshheads,0,1,3) == 1);
    assert(ht_node(fresh,1,4,freshheads,0,2,1) == 2);
    count = 2;
    uint64_t actual[7] = {f,x,0,0,0,0,UINT64_MAX};
    for (size_t i = 0; i < 6; ++i) {
        size_t used = i < 4 ? i+2 : 6;
        extend *fn = i >= 2 && i < 5 ? ht_extend_abs : ht_extend_comb;
        uint64_t next = fn(seq[i],3,ht_class_data,3,type_slots,used,actual,types,
                           fresh,count,4,freshheads,i == 5 ? 7 : 6);
        if (i < 4) {
            assert(next == (i < 2 ? 3 : 4));
            count = next;
        } else {
            assert(!next);
        }
        assert(!memcmp(actual,slots,used*8) && actual[6] == UINT64_MAX);
    }
    assert(!ht_extend_abs(guard,3,guard,3,guard,6,guard,guard,guard,4,4,guard,6));
    assert(!ht_extend_comb(guard,3,guard,3,guard,6,guard,guard,guard,4,4,guard,5));
    assert(!ht_extend_comb("@@@@",4,ht_class_data,3,type_slots,6,actual,types,
                           fresh,4,4,freshheads,7));
    assert(!ht_extend_abs("!%!",3,ht_class_data,3,type_slots,6,actual,types,
                          fresh,4,4,freshheads,7));
    assert(!memcmp(actual,slots,6*8) && actual[6] == UINT64_MAX);
    assert(ht_extend_abs("!%$",3,ht_class_data,3,type_slots,6,actual,types,
                         fresh,4,4,freshheads,7) == 4 && actual[6] == ref(4,3));
    assert(!emit_test(guard,2,UINT64_MAX,3,2,0));
    assert(!emit_test(guard,2,1,2,2,1));
    assert(!emit_test(guard,4,1,2,2,1));
    assert(!emit_test(guard,UINT64_MAX,1,2,2,1));
    assert(!emit_test(guard,0,1,0,0,1));
    assert(emit_test(slots,0,INT32_MAX,1,INT32_MAX,1) == INT32_MAX);
    assert(slots[0] == ref(1,INT32_MAX));
    assert(emit_test(slots,1,1,2,INT32_MAX-1,INT32_MAX) == INT32_MAX);
    assert(slots[1] == ref(INT32_MAX,1));
    free(freshheads);
    assert(!munmap(guard,page));
    free(heads);
    free(th);
    puts("PASS: e and f payloads, variable binders, typed interning, incorrect function, domain, range, capacity and duplicate");
}
