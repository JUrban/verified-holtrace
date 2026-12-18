#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "../src/inst.h"

typedef uint64_t u64;
extern u64 try_srule(struct ht_inst *);

int main(void) {
    u64 slots[6], pairs[6], ends[] = {0,1,5,6,9};
    /* Absolute parent slot 1 and candidate slot 3, with unrelated
       theorems before and after the parent. */
    u64 cells[] = {4, 0,1,3,0, 3, 2,1,1, 0};
    uint32_t cache[7], masks[7];
    struct ht_record wire[6] = {0}, local[6] = {0}, types[2] = {{0,0},{1,0}};
    for (unsigned i = 0; i < 6; ++i) {
        slots[i] = ((u64)(i+1) << 32) | 1;
        cache[i+1] = i+1;
        local[i].key = (u64)(i+1) << 31;
        masks[i+1] = 1u << (i+1);
    }
    struct ht_inst s = {
        .core = {
            .rules = {
                .decl = {.types.records=types, .terms.records=wire, .tms.words=slots},
                .pending='S', .left=1, .nthms=3
            },
            .cells=cells, .ends=ends
        },
        .projection={.pool.records=local, .masks=masks, .cache=cache},
        .ids=pairs, .capacity=6, .used=6
    };
    /* Simultaneous substitutions, reordering and collapse. */
    const u64 source[] = {0,1,1,2,3,2}, expected[] = {1,2,2,3,4,3};
#define RUN() (memcpy(pairs,source,sizeof source), try_srule(&s))
    assert(RUN() == 1 && !memcmp(pairs,expected,sizeof expected));
    cells[8] = 2;
    assert(!RUN());
    cells[8] = 1;
    cells[6] = 1;
    assert(!RUN());
    cells[6] = 2;
    ends[4] = 10;
    cells[9] = 1;
    assert(!RUN()); /* duplicate in otherwise exact image */
    cells[8] = 4;
    assert(!RUN()); /* extra */
    ends[4] = 8;
    assert(!RUN()); /* missing */
    ends[4] = 9;
    cells[8] = 1;
    slots[2]++;
    assert(!RUN() && !memcmp(pairs,source,sizeof source)); /* hypothesis type */
    slots[2]--;
    wire[3].key = UINT64_C(1)<<62;
    assert(!RUN()); /* non-variable source */
    wire[3].key = 0;
    s.core.rules.left = 0;
    s.used = 0;
    ends[4] = 7;
    cells[6] = 4;
    assert(RUN() == 1); /* no substitutions or hypotheses */
    slots[4]++;
    assert(!RUN()); /* non-Boolean conclusion */
    slots[4]--;
    s.used = 4;
    pairs[0]=4; pairs[1]=2; pairs[2]=4; pairs[3]=3;
    cells[6]=2;
    assert(try_srule(&s) == 1); /* first repeated source wins */
    slots[3]++;
    pairs[0]=4; pairs[1]=2; pairs[2]=4; pairs[3]=3;
    assert(!try_srule(&s)); /* check even shadowed operands */
    puts("S rule passed from typed claim through pair validation and both inclusions");
}
