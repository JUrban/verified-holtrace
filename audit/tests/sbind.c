#include <assert.h>
#include <stdio.h>
#include "../src/layout.h"

typedef uint64_t u64;
extern u64 try_sbind(const struct ht_record *, const u64 *, u64 *, u64, const uint32_t *);
extern u64 try_smatch(const struct ht_record *, const uint32_t *, const u64 *, u64, u64, u64, u64);
static u64 slot(u64 id, unsigned type) { return (id << 32) | type; }
int main(void) {
    u64 ok = UINT64_C(1)<<32;
    struct ht_record wire[33] = {0};
    wire[1].key = UINT64_C(1)<<62;
    wire[2].key = UINT64_C(2)<<62;
    wire[3].key = UINT64_C(3)<<62;
    u64 slots[] = {slot(1,10),slot(2,10),slot(3,10),slot(4,10),slot(5,11),
                   slot(31,10),slot(32,10),slot(33,10)};
    uint32_t cache[34] = {[1]=8,[2]=9,[3]=7,[4]=6,[5]=5,[31]=4,[32]=3,[33]=2};
    assert(try_sbind(wire,slots,NULL,0,cache) == ok);
    for (unsigned i = 1; i <= 4; ++i) {
        u64 invalid[] = {0,1,i,0};
        assert(!try_sbind(wire,slots,invalid,2,cache));
    }
    u64 repeated[] = {0,1,0,4};
    assert(!try_sbind(wire,slots,repeated,2,cache));
    u64 pairs[] = {0,1,0,3,5,6,6,5,7,5};
    u64 expected[] = {8,9,8,6,4,3,3,4,2,4};
    u64 result = try_sbind(wire,slots,pairs,5,cache);
    assert(result == (ok | 0x80000003u));
    for (unsigned i = 0; i < 10; ++i) assert(pairs[i] == expected[i]);
    struct ht_record local[9] = {0};
    uint32_t masks[10] = {[8]=2,[9]=0};
    local[7].key = UINT64_C(1)<<31;
    local[8].key = UINT64_C(1)<<62;
    assert(try_smatch(local,masks,pairs,5,(uint32_t)result,8,9));
    assert(!try_smatch(local,masks,pairs,5,(uint32_t)result,8,6));
    puts("S operand preparation tests passed");
}
