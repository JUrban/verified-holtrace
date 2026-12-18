/* Each named term slot gets its own synthetic named ID. The assembly
   reads the original claim order, before check_sets sorts anything. */
static u64 context[36], *term_slots, *left, *right;
static u32 width;
static u64 claims_ok, omitted, extra;
extern u64 try_sclaim(const struct ht_record *, const u32 *, const u64 *,
    u64, u64, const u64 *, const u64 *, const u64 *, const u64 *, const u64 *);

static void prepare_sclaim(u32 n) {
    term_slots = alloc(n,8);
    for (u32 i = 0; i < n; ++i) term_slots[i] = (u64)i << 32;
    context[120/8] = (uintptr_t)term_slots;
    context[256/8] = (uintptr_t)ids;
}

static void check_sclaim(u32 n, const u32 *old, const u32 *q) {
    u32 a = old[4], b = q[4];
    assert(a >= b);
    if (!left || a > width) {
        free(left); free(right);
        width = a;
        left = alloc(width+1,8);
        right = alloc(width+2,8);
    }
    for (u32 j = 0; j < a; ++j) left[j] = old[5+j];
    left[a] = old[3];
    for (u32 j = 0; j < b; ++j) right[j] = q[5+j];
    right[b] = q[3];
#define CLAIM(end) try_sclaim(records,masks,pairs,nbind,affected_x86,context,left,left+a,right,right+(end))
    assert(CLAIM(b) == 1);
    ++claims_ok;
    if (b) {
        u64 saved = right[b-1];
        right[b-1] = q[3];
        assert(!CLAIM(b-1));
        right[b-1] = saved;
        ++omitted;
    }
    for (u32 i = 0; i < n; ++i) {
        u32 j = 0;
        while (j < b && ids[right[j]] != ids[i]) ++j;
        if (j != b) continue;
        right[b] = i;
        right[b+1] = q[3];
        assert(!CLAIM(b+1));
        ++extra;
        break;
    }
#undef CLAIM
}
