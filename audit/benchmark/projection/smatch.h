/* Translate the experiment's nodes to the assembly layout. Use the
   canonical term slot plus one for each variable's named identity. */
#include "../../src/layout.h"
static struct ht_record *records;
static u32 *masks, affected_x86;
static u64 *pairs, accept_count, reject_count;
extern u64 try_smatch(const struct ht_record *, const u32 *, const u64 *,
                      u64, u64, u64, u64);
static void prepare_smatch(void) {
    records = alloc(count,sizeof(*records));
    masks = alloc(count+1,4);
    for (u32 i = 1; i <= count; ++i) {
        Node t = nodes[i];
        u32 k = t.key, v = k & MASK, a = v, b = t.arg, tag = k >> 30;
        if (k < VAR) { tag = 1; a++; b++; }
        else if (k < APP) {
            tag = 0;
            if (b == BOUND) { a = 0; b = v; }
            else { ++a; b = 0; masks[i] = 1u << (a & 31); }
        } else {
            masks[i] = masks[b];
            if (k < LAM) masks[i] |= masks[a];
            else a++;
        }
        records[i-1].key = ((u64)tag << 62) | ((u64)a << 31) | b;
    }
}
static int compare_image(u32 a, u32 b) {
    int answer = match_image(a,b,0);
    if (!type_mode) {
        u64 r = try_smatch(records,masks,pairs,nbind,affected_x86,a,b);
        assert(r == (u64)answer);
        if (r) ++accept_count;
        else ++reject_count;
    }
    return answer;
}
