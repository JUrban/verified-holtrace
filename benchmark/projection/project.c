/* Untrusted representation experiment on extracted, already checked inputs.
   A hash hit is never sufficient for equality. The flag word is an
   over-approximation of free variables. Only absence enables a skip. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

#ifdef NDEBUG
#error Assertions check all measured hypothesis operations
#endif

typedef uint32_t u32;
typedef uint64_t u64;
enum { VAR = 1u<<30, APP = 2u<<30, LAM = 3u<<30, MASK = VAR-1, BOUND = UINT32_MAX };
typedef struct { u32 key, arg, flags, next; } Node;
typedef struct { u32 old, var, depth, result; } Entry;
static Node *nodes;
static Entry *cache;
static u32 *heads, *ids, count, bucket_mask, cache_mask, limit;
static int skip, memo, named;
static u64 visits, hits, skips, collisions, probes, full, abstractions, checked, deletes, free_checks;

#ifdef HT_CHECK_MERGE
extern u64 ht_merge(const u32 *, const u32 *, const u32 *, u32, u32);
static u64 merge_calls[256], merge_bad;
#endif

static void *alloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    if (!p) { perror("calloc"); exit(111); }
    return p;
}
static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec + 1e-9*t.tv_nsec;
}
static inline u32 mix(u32 a, u32 b) {
    u64 t = ((u64)a << 32) | b;
    t ^= t >> 29;
    t *= UINT64_C(0x9e3779b97f4a7c15);
    t ^= t >> 32;
    return (u32)t;
}
static inline u32 bit(u32 v) { return 1u << (mix(v,0) & 31); }
static u32 intern(u32 key, u32 arg) {
    u32 bucket = mix(key,arg) & bucket_mask;
    for (u32 i = heads[bucket]; i; i = nodes[i].next) {
        ++probes;
        if (nodes[i].key == key && nodes[i].arg == arg) return i;
        ++collisions;
    }
    if (count+1 >= limit) { fprintf(stderr,"node limit\n"); exit(1); }
    u32 i = ++count, flags = 0;
    if (key >= APP) {
        flags = nodes[arg].flags;
        if (key < LAM) flags |= nodes[key & MASK].flags;
    } else if (key >= VAR && arg != BOUND) flags = bit(i);
    nodes[i] = (Node){key,arg,flags,heads[bucket]};
    heads[bucket] = i;
    return i;
}
static u32 close_var(u32 id, u32 var, u32 depth) {
    ++visits;
    if (id == var) return intern(VAR | depth, BOUND);
    Node t = nodes[id];
    if (skip && !(t.flags & bit(var))) { ++skips; return id; }
    if (t.key < APP) return id;
    Entry *e = NULL;
    if (memo) {
        e = &cache[(mix(id,var) + depth * 2654435761u) & cache_mask];
        if (e->old == id && e->var == var && e->depth == depth) {
            ++hits;
            return e->result;
        }
    }
    u32 result = id;
    if (t.key >= LAM) {
        assert(depth < MASK);
        u32 body = close_var(t.arg, var, depth+1);
        if (body != t.arg) result = intern(t.key,body);
    } else {
        u32 f = close_var(t.key & MASK,var,depth);
        u32 x = close_var(t.arg,var,depth);
        if ((APP | f) != t.key || x != t.arg) result = intern(APP | f,x);
    }
    if (e) *e = (Entry){id,var,depth,result};
    return result;
}
static int occurs(u32 id, u32 var) {
    Node t = nodes[id];
    if (!(t.flags & bit(var))) return 0;
    if (t.key < APP) return id == var;
    return (t.key < LAM && occurs(t.key & MASK,var)) || occurs(t.arg,var);
}
static void project(const u32 *terms, u32 n) {
    for (u32 i = 0; i < n; ++i) {
        u32 k = terms[2*i], b = terms[2*i+1], a = k & MASK;
        if (k < APP) ids[i] = intern(k,b);
        else {
            assert(a < i && b < i);
            if (k < LAM) ids[i] = intern(APP | ids[a],ids[b]);
            else {
                ++abstractions;
                u32 v = ids[a];
                assert(nodes[v].key >= VAR && nodes[v].key < APP);
                if (named) ids[i] = intern(LAM | v,ids[b]);
                else ids[i] = intern(LAM | nodes[v].arg,close_var(ids[b],v,0));
            }
        }
    }
}

/* Count work for the naive recursive close over the expanded tree,
   including all descendants of closed branches. */
static u64 saturate(u64 x, u64 y) {
    return y > UINT64_MAX-x ? UINT64_MAX : x+y;
}
static void estimate(const u32 *terms, u32 n) {
    u64 *size = alloc(n+1,sizeof(u64));
    for (u32 i = 0; i < n; ++i) {
        u32 a = terms[2*i], b = terms[2*i+1];
        size[i] = 1;
        if (a >= APP) {
            assert(b < i && (a & MASK) < i);
            if (a >= LAM) {
                full = saturate(full,size[b]);
            } else size[i] = saturate(1,size[a & MASK]);
            size[i] = saturate(size[i],size[b]);
        }
    }
    free(size);
}

/* In-place sort of each claim's projection IDs. Check the two-parent
   operations with a single forward merge, optionally skipping one key
   per list. The conclusion representation stays separate. */
static void check_sets(u32 *data, u32 nt, u32 nth, size_t words) {
#ifdef HT_CHECK_MERGE
    u32 **lists = alloc(nth+1,sizeof(*lists));
    u32 *pool = alloc(words+1,sizeof(*pool)), *next = pool;
#else
    (void)words;
#endif
    u32 **db = alloc(nth+1,sizeof(*db)), *p = data;
    for (u32 i = 0; i < nth; ++i) {
        db[i] = p;
        u32 op = p[0], a = p[1], b = p[2], n = p[4], *h = p+5;
        assert(p[3] < nt);
        p[3] = ids[p[3]];
        for (u32 j = 0; j < n; ++j) {
            assert(h[j] < nt);
            u32 v = ids[h[j]], k = j;
            while (k && h[k-1] > v) { h[k] = h[k-1]; --k; }
            assert(!k || h[k-1] != v);
            h[k] = v;
        }
#ifdef HT_CHECK_MERGE
        assert((size_t)(next-pool)+n+1 <= words);
        lists[i] = next;
        memcpy(next,h,n*sizeof(*h));
        next += n;
        *next++ = UINT32_MAX;
#endif
        p += 5+n;
        if (op == 'E' || op == 'P' || op == 'V' || op == 'Z') {
            assert(a < i && b < i);
            u32 *l = db[a], *r = db[b], u = 0, v = 0, j = 0;
            u32 drop_l = op == 'Z' ? r[3] : 0, drop_r = op == 'Z' ? l[3] : 0;
#ifdef HT_CHECK_MERGE
            assert(ht_merge(lists[a],lists[b],lists[i],drop_l,drop_r) == 1);
            ++merge_calls[op];
            /* Zero never denotes a projected term. Change the first word,
               even for an empty claim. Restore it before checking any child. */
            u32 saved = lists[i][0];
            lists[i][0] = 0;
            assert(ht_merge(lists[a],lists[b],lists[i],drop_l,drop_r) == 0);
            lists[i][0] = saved;
            ++merge_bad;
#endif
            while (u < l[4] || v < r[4]) {
                u32 x = u < l[4] ? l[5+u] : UINT32_MAX;
                u32 y = v < r[4] ? r[5+v] : UINT32_MAX;
                if (x == drop_l) { ++u; ++deletes; continue; }
                if (y == drop_r) { ++v; ++deletes; continue; }
                assert(j < n && h[j] == (x < y ? x : y));
                ++j;
                u += (x <= y);
                v += (y <= x);
            }
            assert(j == n);
        } else if (op == 'F') {
            assert(a < i && b < nt && db[a][4] == n);
            for (u32 j = 0; j < n; ++j) {
                ++free_checks;
                assert(db[a][5+j] == h[j] && !occurs(h[j],ids[b]));
            }
        } else if (op == 'U') {
            assert(a < nt && n == 1 && h[0] == ids[a]);
        } else if (op == 'R' || op == 'B') { assert(n == 0); }
        else continue;
        ++checked;
    }
    assert(!*p);
    free(db);
#ifdef HT_CHECK_MERGE
    free(lists); free(pool);
    fprintf(stderr,"verified merge calls E=%"PRIu64" P=%"PRIu64" V=%"PRIu64
            " Z=%"PRIu64" mutations_rejected=%"PRIu64"\n",
            merge_calls['E'],merge_calls['P'],merge_calls['V'],merge_calls['Z'],merge_bad);
#endif
}

#ifdef HT_CHECK_PROJECT
#include "x86.h"
#endif

#ifdef HT_CHECK_ORDER
#include "order.h"
#endif

#ifdef HT_CHECK_ARCHIVE
#include "sets.h"
#endif

#ifdef HT_CHECK_VISIT
#include "visit.h"
#endif

#ifdef HT_CHECK_INST
#include "inst.h"
#endif

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    named = !strcmp(argv[1],"named");
    memo = !strcmp(argv[1],"memo") || !strcmp(argv[1],"both");
    skip = !strcmp(argv[1],"skip") || !strcmp(argv[1],"both");
    if (!named && !skip && !memo && strcmp(argv[1],"naive")) return 2;
    FILE *f = fopen(argv[2],"rb");
    if (!f || fseek(f,0,SEEK_END)) return 2;
    long bytes = ftell(f);
    if (bytes < 12 || bytes % 4) return 2;
    rewind(f);
    size_t words = (size_t)bytes/4;
    u32 *data = alloc(words,4);
    if (fread(data,4,words,f) != words || fclose(f)) return 2;
    size_t offset = 0;
    while (offset+5 <= words && data[offset]) offset += 5ull+data[offset+4];
    assert(offset+3 <= words && data[offset] == 0);
    u32 n = data[offset+1], nth = data[offset+2];
    u32 *terms = data+offset+3;
#ifdef HT_CHECK_INST
    assert(offset+3+2ull*n < words && n < VAR);
#else
    assert(offset+3+2ull*n == words && n < VAR);
#endif
    estimate(terms,n);
    bucket_mask = 1023;
    while (bucket_mask < n) bucket_mask = 2*bucket_mask+1;
    cache_mask = bucket_mask >> 3;
    limit = (u32)((u64)n * 8 + 65536 < VAR ? (u64)n * 8 + 65536 : VAR);
    double t0 = now();
    nodes = alloc(limit,sizeof(Node));
    heads = alloc(bucket_mask+1,sizeof(u32));
    if (memo) cache = alloc(cache_mask+1,sizeof(Entry));
    ids = alloc(n+1,sizeof(u32));
    project(terms,n);
    double t1 = now();
#ifdef HT_CHECK_INST
    assert(!named);
    check_inst(data,n,nth,terms+2ull*n,data+words);
    t1 = now();
#endif
#ifdef HT_CHECK_VISIT
    assert(named);
    check_visit(data,n,nth);
#endif
#ifdef HT_CHECK_ORDER
    if (!named) check_order(data,n,nth);
#endif
#ifdef HT_CHECK_ARCHIVE
    if (!named) check_archive(data,n,nth,offset);
#endif
    if (!named) check_sets(data,n,nth,offset);
    double t2 = now();
#ifdef HT_CHECK_PROJECT
    assert(!named);
    check_x86(terms,n);
#endif
    u64 digest = 0;
    for (u32 i = 0; i < n; ++i) digest = 1000003*digest+ids[i];
    struct rusage ru;
    if (getrusage(RUSAGE_SELF,&ru)) abort();
    printf("{\"mode\":\"%s\",\"terms\":%u,\"claims\":%u,\"nodes\":%u,"
           "\"abstractions\":%"PRIu64",\"naive_visits\":%"PRIu64",\"visits\":%"PRIu64","
           "\"skips\":%"PRIu64",\"hits\":%"PRIu64",\"probes\":%"PRIu64","
           "\"collisions\":%"PRIu64",\"checked_sets\":%"PRIu64",\"deletes\":%"PRIu64","
           "\"free_checks\":%"PRIu64",\"id_digest\":\"%016"PRIx64"\","
           "\"project_s\":%.6f,\"sets_s\":%.6f,\"rss_kib\":%ld}\n",
           argv[1],n,nth,count,abstractions,full,visits,skips,hits,probes,collisions,
           checked,deletes,free_checks,digest,t1-t0,t2-t1,ru.ru_maxrss);
    free(nodes); free(heads); free(cache); free(ids); free(data);
}
