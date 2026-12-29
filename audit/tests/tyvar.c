#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct record { uint64_t key, prev; };
struct ids { uint64_t id, count; };
extern struct ids tyvar_test(const char *, uint64_t, struct record *,
                             uint64_t, uint64_t, uint64_t *,
                             uint64_t, uint64_t, struct record *, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *);

int main(void) {
    uint64_t *names = calloc(1u<<24,8), *types = calloc(1u<<24,8);
    assert(names && types);
    struct record symbols[6], records[3];
    uint64_t slots[6] = {0}, nn = 0, nt = 0, nnew;
    const char *args[] = {"xyz","yz","xyz","axyz","yz"};
    const unsigned ids[] = {1,2,1,3,2}, suffixes[] = {3,3,3,4,4};
    const unsigned distinct[] = {1,2,2,3,3}, symbols_for_type[] = {3,2,4};
    for (size_t i = 0; i < 5; ++i) {
        struct ids r = tyvar_test(args[i],strlen(args[i]),symbols,nn,4,names,
                                  i,6,records,nt,3,types,slots,&nnew);
        assert(r.id == ids[i] && r.count == distinct[i] && nnew == suffixes[i]);
        for (size_t j = 0; j <= i; ++j) {
            assert(slots[j] == ids[j]);
            assert(records[ids[j]-1].key == ((UINT64_C(1)<<62) |
                   ((uint64_t)symbols_for_type[ids[j]-1]<<31)));
        }
        nt = r.count;
        nn = nnew;
    }
    assert(!tyvar_test("",0,symbols,nn,4,names,5,6,records,nt,3,types,slots,&nnew).id);
    assert(!tyvar_test("xyz",3,symbols,nn,4,names,5,5,records,nt,3,types,slots,&nnew).id);
    assert(!tyvar_test("z",1,symbols,nn,4,names,5,6,records,nt,3,types,slots,&nnew).id);
    assert(!tyvar_test("a",1,symbols,nn,nn,names,5,6,records,nt,3,types,slots,&nnew).id);
    assert(!slots[5]);
    assert(tyvar_test("xyz",3,symbols,nn,nn,names,5,6,records,nt,3,types,slots,&nnew).id == 1);
    assert(nnew == nn && slots[5] == 1);
    free(names);
    free(types);
    puts("PASS: type variable names and shared suffixes, duplicate types, independent exhaustion");
}
