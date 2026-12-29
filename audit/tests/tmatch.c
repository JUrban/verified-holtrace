#include <assert.h>
#include <stdio.h>
#include "../src/layout.h"

typedef uint64_t u64;
typedef struct ht_record record;
extern u64 try_tmatch(const record *, const record *, const u64 *,
                      u64, const record *, u64, u64);
static record nodes[394072], named[5], types[9];
static unsigned used;
static u64 key(u64 tag, unsigned a, unsigned b) {
    return (tag << 62) | ((u64)a << 31) | b;
}
static unsigned node(u64 tag, unsigned a, unsigned b) {
    nodes[used++].key = key(tag,a,b);
    return used;
}
int main(void) {
    types[0].key = key(0,0,0); /* bool */
    types[1].key = key(0,0,1); /* ind */
    types[2].key = key(1,1,0); /* A */
    types[3].key = key(1,2,0); /* B */
    types[4].key = key(2,3,4); /* A -> B */
    types[5].key = key(2,1,7); /* bool -> (A -> A) */
    types[6].key = key(2,3,3);
    types[7].key = key(2,1,1);
    types[8].key = key(2,1,8);
    named[0].key = key(0,1,3);
    named[1].key = key(0,1,1);
    named[2].key = key(0,2,1);
    named[3].key = key(0,1,5);
    named[4].key = key(0,1,6);
    unsigned a = node(0,1,0), b = node(0,2,0), c = node(0,3,0);
    unsigned d = node(0,4,0), e = node(0,5,0);
    unsigned zero = node(0,0,0), one = node(0,0,1);
    unsigned x = node(3,1,a), y = node(3,1,b), bound = node(3,1,zero);
    unsigned f = node(3,5,d), g = node(3,6,e), wrong = node(3,9,e);
    unsigned eq = node(1,0,5), sel = node(1,1,5);
    unsigned eq2 = node(1,0,6), sel2 = node(1,1,6);
    unsigned left = node(2,eq,f), right = node(2,eq2,g);
    u64 pairs[] = {3,1,3,2,4,7};
#define MATCH(x,y) try_tmatch(nodes,named,pairs,3,types,(x),(y))
    assert(try_tmatch(nodes,named,NULL,0,types,left,left));
    assert(MATCH(a,b) && !MATCH(a,a) && !MATCH(a,c));
    assert(MATCH(d,e) && !MATCH(e,e));
    assert(MATCH(x,y) && !MATCH(x,bound) && !MATCH(bound,y));
    assert(MATCH(bound,bound) && !MATCH(zero,one));
    assert(MATCH(f,g) && !MATCH(f,wrong));
    assert(MATCH(eq,eq2) && MATCH(sel,sel2) && !MATCH(eq,sel2));
    assert(MATCH(left,right) && !MATCH(left,eq2) && !MATCH(left,left));
    unsigned t = zero;
    for (unsigned i = 0; i < 393216; ++i) t = node(3,1,t);
    assert(MATCH(t,t));
    t = node(3,1,t);
    assert(!MATCH(t,t));
    t = zero;
    for (unsigned i = 0; i < 24; ++i) t = node(2,t,t);
    /* 2^25 - 1 visits. The old 2^24 limit rejected this shared DAG. */
    assert(MATCH(t,t));
    t = node(2,t,t);
    assert(MATCH(t,t));  /* 2^26 - 1 */
    t = node(2,t,t);
    assert(!MATCH(t,t));
    puts("T comparison tests passed");
}
