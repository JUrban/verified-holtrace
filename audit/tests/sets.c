#include "sets.h"
#include <assert.h>
#include <stdio.h>
int main(void) {
    struct ht_record types[2]={{0,0},{1,0}};
    uint64_t slots[6];
    for (unsigned j=0;j<6;++j) slots[j]=((uint64_t)(j+1)<<32)|1;
    uint32_t cache[]={0,11,12,13,14,12,11};
    uint64_t cells[]={0,1,2, 1,2,5, 0,4,2,3}, ends[]={0,3,6,10};
    struct set_context ctx={
      .core={.rules={.decl={.types.records=types,.tms.words=slots},
                     .pending='E',.left=0,.right=1,.nthms=2},
             .cells=cells,.ends=ends},.projection.cache=cache
    };
    assert(try_sets(&ctx)==1);
    slots[4]++;
    assert(try_sets(&ctx)==0);
    slots[4]--;
    cells[8]=1;
    assert(try_sets(&ctx)==0);
    cells[8]=2;
    ctx.core.rules.pending='Z';
    assert(try_sets(&ctx)==0);
    ends[3]=8;
    cells[6]=4;
    assert(try_sets(&ctx)==1);
    cells[6]=0;
    assert(try_sets(&ctx)==0);
    ends[3]=7;
    assert(try_sets(&ctx)==0);
    ends[1]=1; ends[2]=2; ends[3]=3;
    assert(try_sets(&ctx)==1);
    puts("binary hypotheses: union, deletion, empty, missing, duplicate and wrong type");
}
