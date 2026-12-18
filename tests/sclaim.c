#include <assert.h>
#include <stdio.h>
#include "../src/layout.h"

typedef uint64_t u64;
extern u64 try_sclaim(const struct ht_record *, const uint32_t *, const u64 *,
    u64, u64, const u64 *, const u64 *, const u64 *, const u64 *, const u64 *);

int main(void) {
    u64 slots[90], ctx[36] = {0};
    uint32_t cache[91], masks[91];
    struct ht_record records[90] = {0};
    for (unsigned i = 0; i < 90; ++i) {
        slots[i] = (u64)(i+1) << 32;
        cache[i+1] = i+1;
        records[i].key = (u64)(i+1) << 31;
        masks[i+1] = 1u << ((i+1) % 32);
    }
    ctx[120/8] = (uintptr_t)slots;
    ctx[256/8] = (uintptr_t)cache;
    u64 pairs[] = {1,2,2,3,4,3};
    u64 l[] = {0,1,3,0}, r[] = {2,1,1};
#define CHECK(a,b) try_sclaim(records,masks,pairs,3,22,ctx,a,a+sizeof(a)/8-1,b,b+sizeof(b)/8-1)
    assert(CHECK(l,r));
    u64 add[] = {2,1,3,1}, drop[] = {2,1}, wrong[] = {2,1,2};
    assert(!CHECK(l,add) && !CHECK(l,drop) && !CHECK(l,wrong));
    u64 empty[] = {0}, image[] = {1};
    assert(CHECK(empty,image) && !CHECK(empty,empty));
    assert(!CHECK(l,image) && !CHECK(empty,r));
    /* This stage compares sets. Claim uniqueness is a separate call. */
    u64 repeated[] = {2,1,2,1};
    assert(CHECK(l,repeated));
    u64 wide[85], reverse[85];
    for (unsigned i = 0; i < 84; ++i) {
        wide[i] = i+5;
        reverse[83-i] = i+5;
    }
    wide[84] = 0;
    reverse[84] = 1;
    assert(CHECK(wide,reverse));
    reverse[75] = 89;
    assert(!CHECK(wide,reverse));
    puts("S comparison passed for both inclusions, collapse, reordering and 84 hypotheses");
}
