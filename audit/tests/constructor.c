#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct record { uint64_t key, prev; };
struct ids { uint64_t id, count; };
extern const unsigned char ht_class_data[512];
extern struct ids tyvar_test(const char *, uint64_t, struct record *,
                             uint64_t, uint64_t, uint64_t *,
                             uint64_t, uint64_t, struct record *, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *);
extern struct ids ht_constructor(const char *, uint64_t, const unsigned char *,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 struct record *, uint64_t, uint64_t, uint64_t *, uint64_t *);

int main(void) {
    uint64_t *names = calloc(1u<<24,8), *types = calloc(1u<<24,8);
    assert(names && types);
    struct record symbols[1], records[5];
    uint64_t slots[8] = {0}, nn = 0, nt = 0;
    const char *args[] = {"0bool","0ind","A","2!@fun","2 2 1fun","2!!fun","2-4 -5fun"};
    const unsigned ids[] = {1,2,3,4,4,5,4}, counts[] = {1,2,3,4,4,5,5};
    const uint64_t keys[] = {0,1,(UINT64_C(1)<<62)|(UINT64_C(1)<<31),
        (UINT64_C(2)<<62)|(UINT64_C(3)<<31)|2,(UINT64_C(2)<<62)|(UINT64_C(4)<<31)|4};
    for (size_t i = 0; i < 7; ++i) {
        struct ids r;
        if (i == 2) {
            r = tyvar_test(args[i],1,symbols,0,1,names,i,8,records,nt,5,types,slots,&nn);
            assert(nn == 1);
        } else {
            r = ht_constructor(args[i],strlen(args[i]),ht_class_data,0,0,0,
                               i,8,records,nt,5,types,slots);
        }
        assert(r.id == ids[i] && r.count == counts[i]);
        for (size_t j = 0; j <= i; ++j) {
            assert(slots[j] == ids[j]);
            assert(records[ids[j]-1].key == keys[ids[j]-1]);
        }
        nt = r.count;
    }
    const char *reject[] = {"","0ind ","0","2!!foo","2!!fun!","1!fun","2 7 0fun","2!!funX",
                            "2  !@fun","2!@fun"};
    for (size_t i = 0; i < sizeof reject / sizeof *reject; ++i) {
        assert(!ht_constructor(reject[i],strlen(reject[i]),ht_class_data,0,0,0,
                               7,8,records,nt,5,types,slots).id);
        assert(!slots[7]);
    }
    assert(!ht_constructor("0bool",5,ht_class_data,0,0,0,7,7,records,nt,5,types,slots).id);
    assert(ht_constructor("0bool",5,ht_class_data,0,0,0,7,8,records,nt,5,types,slots).id == 1);
    assert(slots[7] == 1);
    free(names);
    free(types);
    puts("PASS: mixed type declarations, nested fun, duplicate slots, malformed and exhausted input");
}
