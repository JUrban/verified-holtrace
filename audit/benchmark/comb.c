/* Warm, single-core component measurement. The sample contains native
   payloads and independently resolved metadata. Nothing here is trusted. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

struct record { uint64_t key, prev; };
struct result { uint64_t id, type; };
struct row { uint32_t nt, nm, tp, fp, xp, f, x, y, len; };
struct payload { uint32_t nt, nm, offset, len; };
struct resolved { uint64_t f, x, y; };
extern const unsigned char ht_class_data[512];
extern struct result ht_comb32(const uint8_t *, uint64_t, const unsigned char *,
                             uint64_t, const uint64_t *, uint64_t, const uint64_t *,
                             const struct record *, struct record *, uint64_t,
                             uint64_t, uint64_t *);
extern uint64_t ht_apply(const struct record *, uint64_t, uint64_t, uint64_t,
                         struct record *, uint64_t, uint64_t, uint64_t *);
extern uint64_t ht_bind(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *);

static double now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static uint64_t key(uint64_t a, uint64_t b) {
    return (UINT64_C(2)<<62) | (a<<31) | b;
}
static void slot(uint64_t *a, uint64_t k) {
    assert(!*a || *a == k);
    *a = k;
}
static struct row getrow(const uint8_t *input, size_t pos, size_t size) {
    struct row r;
    assert(pos + sizeof r <= size);
    memcpy(&r,input+pos,sizeof r);
    assert(r.nt && r.nm && r.nm <= INT32_MAX && r.nt <= INT32_MAX);
    assert(r.fp < r.nm && r.xp < r.nm && r.tp < r.nt);
    assert(r.f && r.x && r.y && r.f <= INT32_MAX && r.x <= INT32_MAX && r.y <= INT32_MAX);
    assert(r.len <= 64 && pos + sizeof r + r.len <= size);
    return r;
}

int main(int argc, char **argv) {
    assert(argc == 2 && !fseek(stdin,0,SEEK_END));
    long len = ftell(stdin);
    assert(len > 0 && len <= UINT32_MAX);
    size_t size = len;
    rewind(stdin);
    uint8_t *input = malloc(size);
    assert(input && fread(input,1,size,stdin)==size);
    size_t n = 0, nt = 0, nm = 0, nf = 0, bytes = 0;
    for (size_t pos = 0; pos < size; ++n) {
        struct row r = getrow(input,pos,size);
        assert(nt <= r.nt && nm <= r.nm);
        nt = r.nt;
        nm = r.nm;
        if (nf < r.f) nf = r.f;
        bytes += r.len;
        pos += sizeof r + r.len;
    }
    uint64_t *tys = calloc(nt,8), *tms = calloc(nm,8), *keys = malloc(n*8);
    struct record *type = calloc(nf,sizeof(*type)), *term = malloc(n*sizeof(*term));
    struct payload *ps = malloc(n*sizeof(*ps));
    struct resolved *rs = malloc(n*sizeof(*rs));
    struct result *results = malloc(n*sizeof(*results));
    uint8_t *wire = malloc(bytes);
    const size_t bins = 1u<<24;
    uint64_t *heads = malloc(bins*8);
    assert(tys && tms && keys && type && term && ps && rs && results && wire && heads);
    size_t offset = 0, pos = 0;
    for (size_t i = 0; i < n; ++i) {
        struct row r = getrow(input,pos,size);
        uint64_t f = ((uint64_t)(r.fp+1)<<32) | r.f;
        uint64_t x = ((uint64_t)(r.xp+1)<<32) | r.x;
        slot(&tys[r.tp],r.y);
        slot(&tms[r.fp],f);
        slot(&tms[r.xp],x);
        slot(&type[r.f-1].key,key(r.x,r.y));
        keys[i] = key(r.fp+1,r.xp+1);
        rs[i] = (struct resolved){f,x,r.y};
        ps[i] = (struct payload){r.nt,r.nm,offset,r.len};
        memcpy(wire+offset,input+pos+sizeof r,r.len);
        offset += r.len;
        pos += sizeof r+r.len;
    }
    free(input);
    memset(term,0xcc,n*sizeof(*term));
    memset(results,0xff,n*sizeof(*results));
    memset(heads,0xff,bins*8);
    __asm__ volatile("" : : "r"(term), "r"(results), "r"(heads) : "memory");
    memset(heads,0,bins*8);
    size_t count = 0;
    double start = now();
    if (!strcmp(argv[1],"payload")) {
        for (size_t i = 0; i < n; ++i) {
            struct payload p = ps[i];
            results[i] = ht_comb32(wire+p.offset,p.len,ht_class_data,p.nt,tys,p.nm,tms,
                                   type,term,count,n,heads);
            count += results[i].id > count;
        }
    } else if (!strcmp(argv[1],"typed")) {
        for (size_t i = 0; i < n; ++i) {
            struct resolved r = rs[i];
            uint64_t id = ht_apply(type,r.f,r.x,r.y,term,count,n,heads);
            results[i] = (struct result){id,r.y};
            count += id > count;
        }
    } else {
        assert(!strcmp(argv[1],"intern"));
        for (size_t i = 0; i < n; ++i) {
            uint64_t id = ht_bind(term,count,n,keys[i],heads);
            results[i] = (struct result){id,rs[i].y};
            count += id > count;
        }
    }
    double elapsed = now()-start;
    uint64_t sum = 0;
    for (size_t i = 0; i < n; ++i) {
        struct result r = results[i];
        assert(r.id && r.id <= count && term[r.id-1].key == keys[i] && r.type == rs[i].y);
        sum = sum*31+r.id;
    }
    printf("%zu %zu %zu %" PRIu64 " %.9f\n", n,bytes,count,sum,elapsed);
}
