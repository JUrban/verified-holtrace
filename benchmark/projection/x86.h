/* Included by project.c for a differential test. Intern named keys first
   so duplicate declarations have one named ID. Constants (including
   definitions outside the verified fragment) use opaque exact IDs. */
#include "../../src/project.h"
#include "pages.h"

extern u64 ht_bind(struct ht_record *, u64, u64, u64, u64 *);

static u64 packed(u32 tag, u32 a, u32 b) {
    return ((u64)tag << 62) | ((u64)a << 31) | b;
}
static void check_x86(const u32 *terms, u32 n) {
    u32 *slot = alloc(n+1, 4), *var = alloc(count+1, 4);
    /* Full-segment trials use the 24-bit mask for both dictionaries. */
    u32 wire_cap = n | 0xffffffu, projected_cap = count | 0xffffffu;
    struct table wire_table = new_table();
    struct ht_record *wire = alloc(wire_cap, sizeof(*wire));
    u32 used = 0;
    long faults = minor_faults();
    double start = now();
    for (u32 i = 0; i < n; ++i) {
        u32 k = terms[2*i], a = k & MASK, b = terms[2*i+1];
        u64 key = k < VAR ? packed(1,a+1,b+1) :
                  k < APP ? packed(0,a+1,b+1) :
                  packed(k >> 30,slot[a],slot[b]);
        slot[i] = ht_bind(wire,used,wire_cap,key,wire_table.heads);
        assert(slot[i] && slot[i] <= used+1);
        used += (slot[i] > used);
        if (k >= VAR && k < APP) var[ids[i]] = slot[i];
    }
    double named_s = now() - start;
    end_table(wire_table,"named",named_s,minor_faults()-faults);
    struct table projection_table = new_table();
    struct ht_projection p = {
        {alloc(projected_cap, sizeof(struct ht_record)),0,projected_cap,projection_table.heads},
        alloc(projected_cap+1,4),alloc(wire_cap+1,4),0,wire,UINT64_MAX
    };
    faults = minor_faults();
    double t = now();
    assert(used && ht_project(&p,used));
    double elapsed = now()-t;
    end_table(projection_table,"projection",elapsed,minor_faults()-faults);
    assert(p.pool.used == count && p.filled == used);
    for (u32 i = 0; i < n; ++i) assert(ids[i] == p.cache[slot[i]]);
    for (u32 i = 1; i <= count; ++i) {
        u32 k = nodes[i].key, a = k & MASK, b = nodes[i].arg;
        u64 key = k < VAR ? packed(1,a+1,b+1) :
                  k < APP ? (b == BOUND ? packed(0,0,a) : packed(0,var[i],0)) :
                  packed(k >> 30,a+(k >= LAM),b);
        assert(p.pool.records[i-1].key == key);
        u32 mask = k >= APP ? (p.masks[b] | (k < LAM ? p.masks[a] : 0)) :
                   (var[i] ? (1u << (var[i] & 31)) : 0);
        assert(p.masks[i] == mask);
    }
    fprintf(stderr,"x86 named=%u slots=%u nodes=%u work=%"PRIu64" project_s=%.6f\n",
            used,n,count,UINT64_MAX-p.fuel,elapsed);
    free(slot); free(var); free(wire);
    free(p.pool.records); free(p.masks); free(p.cache);
}
