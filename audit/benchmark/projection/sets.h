/* Exercise the full archive walk against all accepted E/P/V/Z claims.
   Synthetic type slot 1 is Bool, and 2 is a deliberately invalid type
   for a hypothesis. The extractor already checked the real terms. */
#include "../../tests/sets.h"

static void check_archive(u32 *data, u32 nt, u32 nth, size_t words) {
    u64 *ends=alloc(nth+1,8), *cells=alloc(words+1,8), *slots=alloc(nt+1,8);
    u32 *cache=alloc(nt+1,4), *p=data;
    struct ht_record types[2]={{0,0},{1,0}};
    struct set_context ctx={
        .core={.rules.decl={.types.records=types,.tms.words=slots},.cells=cells,.ends=ends},
        .projection.cache=cache
    };
    for (u32 i=0;i<nt;++i) {
        slots[i]=((u64)(i+1)<<32)|1;
        cache[i+1]=ids[i];
    }
    u64 count=0, type_errors=0, duplicates=0;
    for (u32 i=0;i<nth;++i) {
        u32 op=p[0], a=p[1], b=p[2], n=p[4], *h=p+5;
        u64 j=ends[i];
        assert(j+n<words && p[3]<nt);
        for (u32 k=0;k<n;++k) {
            assert(h[k]<nt);
            cells[j+k]=h[k];
        }
        cells[j+n]=p[3];
        ends[i+1]=j+n+1;
        p+=5+n;
        if (op!='E' && op!='P' && op!='V' && op!='Z') continue;
        assert(a<i && b<i);
        ctx.core.rules.pending=op;
        ctx.core.rules.left=a;
        ctx.core.rules.right=b;
        ctx.core.rules.nthms=i;
        assert(try_sets(&ctx)==1);
        ++count;
        if (n) {
            slots[h[0]]++;
            assert(try_sets(&ctx)==0);
            slots[h[0]]--;
            ++type_errors;
        }
        if (n>=2) {
            cells[j+1]=h[0];
            assert(try_sets(&ctx)==0);
            cells[j+1]=h[1];
            ++duplicates;
        }
    }
    fprintf(stderr,"archive checks=%"PRIu64" wrong-type=%"PRIu64" duplicate=%"PRIu64"\n",
            count,type_errors,duplicates);
    free(slots); free(cache); free(ends); free(cells);
}
