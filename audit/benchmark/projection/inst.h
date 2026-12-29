/* Compare a source and a claimed result directly, allocating no image
   terms and inventing no names. Inputs come from --inst, not hostile
   bytes. Type checking of the substitutions is upstream of this test. */
typedef struct {
    u64 calls, pairs, repeats, visits, pruned, type_visits, probes, depth;
    u64 hyps, attempts, reordered, collapsed, max_h, max_pairs;
} Profile;
typedef struct { u32 from, to; } Binding;
static Profile stats[2], *stat;
static const u32 **ty, *symbol;
static u32 *tv, *tv_term;
static Binding *bindings;
static u32 nbind, affected;
static int type_mode;

static u32 lookup(u32 v) {
    for (u32 j = 0; j < nbind; ++j) {
        ++stat->probes;
        if (bindings[j].from == v) return bindings[j].to;
    }
    return v;
}

static int match_type(u32 a, u32 b) {
    ++stat->type_visits;
    if (tv && !(tv[a] & affected)) return a == b;
    const u32 *x = ty[a], *y = ty[b];
    if (!x[2]) return lookup(a) == b;
    if (x[1] != y[1] || x[2] != y[2]) return 0;
    for (u32 j = 1; j < x[2]; ++j)
        if (!match_type(x[2+j],y[2+j])) return 0;
    return 1;
}

static int match_image(u32 a, u32 b, u32 depth) {
    for (;;) {
        ++stat->visits;
        if (depth > stat->depth) stat->depth = depth;
        Node x = nodes[a];
        if (type_mode ? (tv_term && !(tv_term[a] & affected)) : !(x.flags & affected)) {
            ++stat->pruned;
            return a == b;
        }
        if (!type_mode && x.key < APP) return lookup(a) == b;
        Node y = nodes[b];
        if ((x.key ^ y.key) & ~MASK) return 0;
        if (x.key < APP) {
            if (x.arg == BOUND || y.arg == BOUND) return a == b;
            return symbol[x.key & MASK] == symbol[y.key & MASK] && match_type(x.arg,y.arg);
        }
        if (x.key < LAM) {
            if (!match_image(x.key & MASK,y.key & MASK,depth+1)) return 0;
        } else if (type_mode ? !match_type(x.key & MASK,y.key & MASK) : x.key != y.key)
            return 0;
        a = x.arg;
        b = y.arg;
    }
}

#ifdef HT_CHECK_SMATCH
#include "smatch.h"
#ifdef HT_CHECK_SCLAIM
#include "sclaim.h"
#endif
#else
static int compare_image(u32 a, u32 b) { return match_image(a,b,0); }
#endif

static void build_type_filter(u32 nt) {
    tv = alloc(nt+1,sizeof(u32));
    tv_term = alloc(count+1,sizeof(u32));
    for (u32 i = 0; i < nt; ++i) {
        const u32 *x = ty[i];
        if (!x[2]) tv[i] = bit(x[0]);
        for (u32 j = 1; j < x[2]; ++j) {
            assert(x[2+j] < i);
            tv[i] |= tv[x[2+j]];
        }
    }
    for (u32 i = 1; i <= count; ++i) {
        Node t = nodes[i];
        if (t.key < APP) tv_term[i] = t.arg == BOUND ? 0 : tv[t.arg];
        else tv_term[i] = tv_term[t.arg] |
             (t.key < LAM ? tv_term[t.key & MASK] : tv[t.key & MASK]);
    }
}

/* The destination hypotheses are distinct (checked by check_sets).
   Several members of the source may have the same image. */
static void check_inst(const u32 *data, u32 n, u32 nth, const u32 *p, const u32 *end) {
    int mutate = getenv("HT_MUTATE") != NULL;
    u32 nt = *p++;
    ty = alloc(nt+1,sizeof(*ty));
    for (u32 i = 0; i < nt; ++i) {
        assert(end-p >= 3 && p[0] <= i && p[1] && p[2] <= nt+1);
        ty[i] = p;
        p += 3+(p[2] ? p[2]-1 : 0);
    }
    assert(end-p >= n);
    symbol = p;
    p += n;
#ifdef HT_CHECK_SMATCH
    prepare_smatch();
#ifdef HT_CHECK_SCLAIM
    prepare_sclaim(n);
#endif
#endif
    double start = now();
    if (getenv("HT_TYPE_MASK")) build_type_filter(nt);
    double begin = now();
    const u32 **db = alloc(nth+1,sizeof(*db));
    u32 capacity = 0, room = 0;
    unsigned char *seen = NULL;
    for (u32 i = 0; i < nth; ++i) {
        const u32 *q = db[i] = data;
        data += 5+q[4];
        if (q[0] != 'S' && q[0] != 'T') continue;
        assert(end-p >= 3 && p[0] == q[0] && p[1] < i);
        const u32 *old = db[p[1]];
        type_mode = q[0] == 'T';
        stat = stats+type_mode;
        nbind = p[2];
        p += 3;
        assert(end-p >= 2LL*nbind);
        if (nbind > capacity) {
#ifdef HT_CHECK_SMATCH
            free(pairs);
            pairs = alloc(nbind,2*sizeof(*pairs));
#endif
            free(bindings);
            bindings = alloc(capacity = nbind,sizeof(*bindings));
        }
        stat->calls++;
        stat->pairs += nbind;
        if (nbind > stat->max_pairs) stat->max_pairs = nbind;
        affected = 0;
        for (u32 j = 0; j < nbind; ++j, p += 2) {
            assert(p[0] < (type_mode ? nt : n) && p[1] < (type_mode ? nt : n));
            u32 v = type_mode ? ty[p[0]][0] : ids[p[0]];
            u32 w = type_mode ? ty[p[1]][0] : ids[p[1]];
            assert(type_mode ? !ty[v][2] : (nodes[v].key >= VAR && nodes[v].key < APP));
            for (u32 k = 0; k < j; ++k)
                if (bindings[k].from == v) { ++stat->repeats; break; }
            bindings[j] = (Binding){v,w};
            affected |= bit(v);
        }
#ifdef HT_CHECK_SMATCH
        if (!type_mode) {
            affected_x86 = 0;
            for (u32 j = 0; j < nbind; ++j) {
                pairs[2*j] = bindings[j].from;
                pairs[2*j+1] = bindings[j].to;
                affected_x86 |= masks[bindings[j].from];
            }
        }
#endif
#ifdef HT_CHECK_SCLAIM
        if (!type_mode) check_sclaim(n,old,q);
#endif
        u32 a = ids[old[3]], b = ids[q[3]];
        assert(compare_image(a,b));
        if (mutate) {
            Profile saved = *stat;
            assert(count >= 2 && !compare_image(a,b == 1 ? 2 : 1));
            *stat = saved;
        }
        stat->hyps += old[4];
        if (old[4] > stat->max_h) stat->max_h = old[4];
        assert(q[4] <= old[4]);
        if (!old[4]) continue;
        assert(q[4] > 0);
        if (q[4] > room) {
            free(seen);
            seen = alloc(room = q[4],1);
        }
        memset(seen,0,q[4]);
        int moved = 0;
        for (u32 j = 0; j < old[4]; ++j) {
            u32 k = 0;
            for (; k < q[4]; ++k) {
                ++stat->attempts;
                if (compare_image(ids[old[5+j]],ids[q[5+k]])) break;
            }
            assert(k < q[4]);
            seen[k] = 1;
            moved |= j != k;
        }
        for (u32 j = 0; j < q[4]; ++j) assert(seen[j]);
        if (q[4] < old[4]) ++stat->collapsed;
        else stat->reordered += moved;
    }
    assert(p == end && !*data);
    double finish = now();
#ifdef HT_CHECK_SMATCH
    assert(accept_count == stats[0].calls + stats[0].hyps);
    assert(reject_count == (mutate ? stats[0].calls : 0) + stats[0].attempts - stats[0].hyps);
    fprintf(stderr,"smatch agreed on %"PRIu64" matches and %"PRIu64" mismatches\n",
            accept_count,reject_count);
#ifdef HT_CHECK_SCLAIM
    assert(claims_ok == stats[0].calls);
    fprintf(stderr,"sclaim agreed on %"PRIu64" claims, rejected %"PRIu64
            " omissions and %"PRIu64" extra hypotheses\n",claims_ok,omitted,extra);
    free(left); free(right); free(term_slots);
#endif
    free(records); free(masks); free(pairs);
#endif
    for (int i = 0; i < 2; ++i) {
        Profile r = stats[i];
        fprintf(stderr,"{\"rule\":\"%c\",\"calls\":%"PRIu64",\"pairs\":%"PRIu64
            ",\"repeats\":%"PRIu64",\"visits\":%"PRIu64",\"pruned\":%"PRIu64
            ",\"type_visits\":%"PRIu64",\"probes\":%"PRIu64",\"depth\":%"PRIu64
            ",\"hyps\":%"PRIu64",\"attempts\":%"PRIu64",\"reordered\":%"PRIu64
            ",\"collapsed\":%"PRIu64",\"max_h\":%"PRIu64",\"max_pairs\":%"PRIu64
            ",\"mutations\":%"PRIu64"}\n",i?'T':'S',r.calls,r.pairs,r.repeats,r.visits,
            r.pruned,r.type_visits,r.probes,r.depth,r.hyps,r.attempts,r.reordered,
            r.collapsed,r.max_h,r.max_pairs,mutate ? r.calls : 0);
    }
    fprintf(stderr,"{\"filter_s\":%.6f,\"compare_s\":%.6f}\n",begin-start,finish-begin);
    free(db); free(tv); free(tv_term); free(ty); free(bindings); free(seen);
}
