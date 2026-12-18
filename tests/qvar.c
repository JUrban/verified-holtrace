#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../src/layout.h"

extern const unsigned char ht_class_data[512];
extern uint64_t test_qvar(const char *, uint64_t, struct ht_declarations *, uint64_t);

int main(void) {
    struct ht_record names[4], terms[4];
    uint64_t types[] = {1,2,1}, slots[7] = {0};
    struct ht_declarations ctx = {
        .classes=ht_class_data,.tys={types,3,3},.tms={slots,0,7},
        .names={names,0,4,calloc(1u<<24,8)},.terms={terms,0,4,calloc(1u<<24,8)}
    };
    assert(ctx.names.heads && ctx.terms.heads);
    const char *args[] = {"!T","0 T","@T","!T","-1 T","1 T"};
    const char prefixes[] = "vcccvv";
    const unsigned ids[] = {1,2,3,2,1,4};
    const unsigned symbol[] = {2,3,3,2}, ty[] = {1,1,2,2};
    for (unsigned i=0; i<6; i++) {
        assert(test_qvar(args[i],strlen(args[i]),&ctx,prefixes[i]));
        assert(ctx.tms.used==i+1);
        for (unsigned j=0; j<=i; j++) {
            uint64_t id=ids[j];
            assert(slots[j]==((id<<32)|ty[id-1]));
            assert(terms[id-1].key==(((uint64_t)symbol[id-1]<<31)|ty[id-1]));
        }
    }
    assert(ctx.names.used==3 && ctx.terms.used==4);
    assert(names[0].key=='T' && names[1].key==256+'v' && names[2].key==256+'c');
    const char *bad[] = {"","!","0 ","-4T","$T","3T","01T"};
    for (unsigned i=0; i<sizeof bad/sizeof *bad; i++)
        assert(!test_qvar(bad[i],strlen(bad[i]),&ctx,'c'));
    ctx.names.capacity=3;
    assert(!test_qvar("!X",2,&ctx,'v'));
    assert(ctx.tms.used==6 && !slots[6]);
    assert(test_qvar("!T",2,&ctx,'c') && slots[6]==slots[1]);
    assert(!test_qvar("!T",2,&ctx,'c'));
    free(ctx.names.heads);
    free(ctx.terms.heads);
    puts("PASS: qualified names, shared suffixes, aliased types and exact capacities");
}
