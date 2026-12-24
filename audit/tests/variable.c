#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct record { uint64_t key, prev; };
extern const unsigned char ht_class_data[512];
extern uint64_t variable_test(const char *, uint64_t, const unsigned char *,
                              uint64_t, const uint64_t *, uint64_t,
                              uint64_t *, uint64_t, uint64_t, struct record *,
                              uint64_t, uint64_t, uint64_t *, struct record *,
                              uint64_t, uint64_t, uint64_t *, uint64_t *);

int main(void) {
    uint64_t *names = calloc(1u<<24,8), *terms = calloc(1u<<24,8);
    assert(names && terms);
    struct record symbols[4], records[4];
    uint64_t slots[7] = {0}, nn = 0, nt = 0, next;
    const uint64_t types[] = {1,2,1};
    const char *args[] = {"!xy","0 xy","@xy","-1y","!zxy","1xy"};
    const unsigned ids[] = {1,1,2,3,4,2}, names_used[] = {2,2,2,2,3,3};
    const unsigned counts[] = {1,1,2,3,4,4}, syms[] = {2,2,1,3}, tys[] = {1,2,1,1};
    for (size_t i = 0; i < 6; ++i) {
        nt = variable_test(args[i],strlen(args[i]),ht_class_data,3,types,0,
                           slots,i,7,records,nt,4,terms,symbols,nn,3,names,&next);
        assert(nt == counts[i] && next == names_used[i]);
        nn = next;
        for (size_t j = 0; j <= i; ++j) {
            uint64_t id = ids[j], ty = tys[id-1];
            assert(slots[j] == ((id<<32) | ty));
            assert(records[id-1].key == (((uint64_t)syms[id-1]<<31) | ty));
        }
    }
    const char *reject[] = {"","!","@","0 ","-4xy","$xy","3xy","01xy","@y","!x"};
    for (size_t i = 0; i < sizeof reject / sizeof *reject; ++i)
        assert(!variable_test(reject[i],strlen(reject[i]),ht_class_data,3,types,0,
                              slots,6,7,records,nt,4,terms,symbols,nn,nn,names,&next));
    assert(!variable_test("!xy",3,ht_class_data,3,types,0,slots,6,6,records,nt,4,terms,
                          symbols,nn,nn,names,&next));
    assert(!slots[6]);
    assert(variable_test("!xy",3,ht_class_data,3,types,0,slots,6,7,records,nt,4,terms,
                         symbols,nn,nn,names,&next) == 4);
    assert(slots[6] == (UINT64_C(1)<<32)+1 && next == nn);
    free(names);
    free(terms);
    puts("PASS: typed variable identity, name suffix sharing, alias types and full arrays");
}
