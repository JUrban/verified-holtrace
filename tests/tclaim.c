#include <assert.h>
#include <stdio.h>
#include "../src/layout.h"

typedef uint64_t u64;
typedef struct ht_record record;
extern u64 try_sclaim(const record *, const record *, const u64 *,
    u64, const record *, const u64 *, const u64 *, const u64 *, const u64 *, const u64 *);

int main(void) {
    u64 slots[6], ctx[36] = {0};
    uint32_t cache[7] = {0};
    record projected[6] = {0}, named[6] = {0}, types[3] = {0};
    types[0].key = (1ULL << 62) | (1ULL << 31); /* A */
    types[1].key = (1ULL << 62) | (2ULL << 31); /* B */
    types[2].key = 0; /* bool */
    for (unsigned i = 0; i < 6; ++i) {
        slots[i] = (u64)(i+1) << 32;
        cache[i+1] = i+1;
        projected[i].key = (u64)(i+1) << 31;
        named[i].key = ((u64)(i/3+1) << 31) | (i%3+1);
    }
    ctx[120/8] = (uintptr_t)slots;
    ctx[256/8] = (uintptr_t)cache;
    /* x:A, x:B and y:B have just two distinct images under A,B := bool. */
    u64 pairs[] = {1,3,2,3}, parent[] = {0,1,4,0}, child[] = {5,2,2};
#define CHECK(a,b) try_sclaim(projected,named,pairs,2,types,ctx,a,a+sizeof(a)/8-1,b,b+sizeof(b)/8-1)
    assert(CHECK(parent,child));
    u64 add[] = {5,2,3,2}, drop[] = {5,2}, wrong[] = {2,5,5};
    assert(!CHECK(parent,add) && !CHECK(parent,drop) && !CHECK(parent,wrong));
    u64 empty[] = {0}, image[] = {2};
    assert(CHECK(empty,image) && !CHECK(empty,empty));
    assert(!CHECK(parent,image) && !CHECK(empty,child));
    puts("T comparison passed for both inclusions, collapse and reordering");
}
