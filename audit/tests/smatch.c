#include <assert.h>
#include <stdio.h>
#include "../src/layout.h"

typedef uint64_t u64;
extern u64 try_smatch(const struct ht_record *, const uint32_t *, const u64 *,
                      u64, u64, u64, u64);
static struct ht_record records[394072];
static uint32_t masks[394073];
static unsigned used;
static unsigned node(u64 tag, unsigned a, unsigned b) {
    records[used++].key = (tag << 62) | ((u64)a << 31) | b;
    masks[used] = tag == 2 ? masks[a] | masks[b] : tag == 3 ? masks[b] :
                  tag == 0 && a ? 1u << (a % 32) : 0;
    return used;
}
int main(void) {
    unsigned x = node(0,1,0), y = node(0,2,0), z = node(0,33,0);
    unsigned b = node(0,0,0), k = node(1,0,1);
    unsigned ax = node(3,1,x), ay = node(3,1,y), az = node(3,1,z);
    unsigned ab = node(3,1,b), wrong = node(3,2,y);
    unsigned xx = node(2,x,x), yy = node(2,y,y), yx = node(2,y,x);
    u64 pairs[] = {x,y,x,z,y,k};
    assert(try_smatch(records,masks,NULL,0,0,x,x));
    assert(!try_smatch(records,masks,NULL,0,0,x,y));
#define MATCH(a,c) try_smatch(records,masks,pairs,3,6,(a),(c))
    assert(MATCH(x,y) && !MATCH(x,z) && !MATCH(x,x));
    assert(MATCH(y,k) && !MATCH(y,y));
    assert(MATCH(z,z) && !MATCH(z,y));
    assert(MATCH(ax,ay) && !MATCH(ax,az) && !MATCH(ax,ab) && !MATCH(ax,wrong));
    assert(MATCH(ab,ab) && !MATCH(ab,ay));
    assert(MATCH(xx,yy) && !MATCH(xx,yx) && !MATCH(xx,ay) && !MATCH(ax,yy));
    assert(try_smatch(records,masks,(u64[]){x,xx},1,2,x,xx));
    /* A collision forces the full walk but cannot change z. */
    unsigned t = z;
    for (unsigned i = 0; i < 393216; ++i) t = node(2,b,t);
    assert(MATCH(t,t));
    t = node(2,b,t);
    assert(!MATCH(t,t));
    t = z;
    for (unsigned i = 0; i < 23; ++i) t = node(2,t,t);
    assert(MATCH(t,t));
    t = node(2,t,t);
    assert(!MATCH(t,t));
    puts("S comparison tests passed");
}
