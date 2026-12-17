/* Reference decoder checks at the exact end of a readable range. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct result { uint64_t distance, left; };
extern struct result ht_index32(const unsigned char *, uint64_t, const unsigned char *, uint64_t);
extern struct result ht_slot32(const unsigned char *, uint64_t, const unsigned char *, uint64_t);
extern struct result duo_test(const unsigned char *, uint64_t, const unsigned char *,
                              uint64_t, uint64_t, uint64_t *);
extern struct result ht_fetch32(const unsigned char *, uint64_t, const unsigned char *,
                                uint64_t, const uint64_t *);
extern uint64_t ht_tycon32(const unsigned char *, uint64_t, const unsigned char *,
                           uint64_t, const uint64_t *);
extern uint64_t ht_fun32(const unsigned char *, uint64_t, const unsigned char *,
                         uint64_t, const uint64_t *);
extern struct result pair_test(const unsigned char *, uint64_t, const unsigned char *,
                               uint64_t, const uint64_t *, uint64_t *);
extern struct result args_test(const unsigned char *, uint64_t, const unsigned char *,
                               uint64_t, const uint64_t *, uint64_t,
                               const uint64_t *, uint64_t *);
static uint64_t type_slots[10000];
static uint64_t arena[10000];
extern const unsigned char ht_class_data[512];

static struct result model(const unsigned char *p, size_t n, uint64_t count) {
    const struct result fail = {0,UINT64_MAX};
    if (!n) return fail;
    const unsigned char offsets[] = "!@#$%^&*()";
    for (unsigned i = 0; i < 10; ++i) {
        if (p[0] == offsets[i])
            return i < count ? (struct result){i,n-1} : fail;
    }
    int neg = p[0] == '-';
    p += neg;
    n -= neg;
    size_t i = 0;
    __uint128_t acc = 0;
    for (; i < n; ++i) {
        unsigned c = p[i];
        if (c >= '0' && c <= '9') c -= '0';
        else if (c >= 'A' && c <= 'V') c -= 'A'-10;
        else break;
        acc = acc * 32 + c;
        if (acc > UINT64_MAX) return fail;
    }
    if (!i || (i > 1 && p[0] == '0')) return fail;
    i += i < n && p[i] == ' ';
    if (neg) {
        if (!acc || acc > count) return fail;
        return (struct result){acc-1,n-i};
    }
    if (acc >= count) return fail;
    return (struct result){count-1-acc,n-i};
}

static uint64_t tycon(const unsigned char *p, size_t n, size_t count) {
    if (n == 5 && !memcmp(p,"0bool",5)) return 0;
    if (n == 4 && !memcmp(p,"0ind",4)) return 1;
    if (!n || p[0] < '0' || p[0] > '9') return UINT64_MAX;
    // Reading the absolute number 2 among 3 elements yields distance 0.
    struct result arity = model(p,n,3);
    if (arity.left == UINT64_MAX || arity.distance != 0) return UINT64_MAX;
    struct result x = model(p+n-arity.left,arity.left,count);
    if (x.left == UINT64_MAX) return UINT64_MAX;
    struct result y = model(p+n-x.left,x.left,count);
    if (y.left != 3 || memcmp(p+n-3,"fun",3)) return UINT64_MAX;
    return (UINT64_C(2)<<62) | (type_slots[count-1-x.distance]<<31)
                             | type_slots[count-1-y.distance];
}

static void check(const unsigned char *p, size_t n) {
    const uint64_t sizes[] = {0,1,2,9,10,31,32,33,9999,10000,UINT64_MAX-1,UINT64_MAX};
    for (size_t j = 0; j < sizeof sizes / sizeof *sizes; ++j) {
        struct result r = ht_index32(p,n,ht_class_data,sizes[j]);
        struct result m = model(p,n,sizes[j]);
        assert(r.left == m.left);
        struct result slot = ht_slot32(p,n,ht_class_data,sizes[j]);
        assert(slot.left == m.left);
        if (slot.left != UINT64_MAX)
            assert(slot.distance == sizes[j]-1-m.distance);
        uint64_t other = sizes[(j+3) % (sizeof sizes / sizeof *sizes)], right;
        struct result duo = duo_test(p,n,ht_class_data,sizes[j],other,&right);
        struct result d = m.left == UINT64_MAX ? m : model(p+(n-m.left),m.left,other);
        assert(duo.left == d.left);
        if (duo.left != UINT64_MAX) {
            assert(duo.distance == sizes[j]-1-m.distance);
            assert(right == other-1-d.distance);
        }
        if (sizes[j] <= 10000) {
            const uint64_t *a = arena + 10000 - sizes[j];
            struct result f = ht_fetch32(p,n,ht_class_data,sizes[j],a);
            assert(f.left == m.left);
            if (f.left != UINT64_MAX)
                assert(f.distance == a[sizes[j]-1-m.distance]);
            uint64_t second;
            struct result pair = pair_test(p,n,ht_class_data,sizes[j],a,&second);
            struct result next = m.left == UINT64_MAX ? m :
                model(p+(n-m.left),m.left,sizes[j]);
            assert(pair.left == next.left);
            if (next.left != UINT64_MAX) {
                assert(pair.distance == a[sizes[j]-1-m.distance]);
                assert(second == a[sizes[j]-1-next.distance]);
            }
            uint64_t fun = ht_fun32(p,n,ht_class_data,sizes[j],type_slots);
            uint64_t key = UINT64_MAX;
            if (next.left == 3 && !memcmp(p+n-3,"fun",3)) {
                uint64_t x = type_slots[sizes[j]-1-m.distance];
                uint64_t y = type_slots[sizes[j]-1-next.distance];
                key = (UINT64_C(2)<<62) | (x<<31) | y;
            }
            assert(fun == key);
            assert(ht_tycon32(p,n,ht_class_data,sizes[j],type_slots) == tycon(p,n,sizes[j]));
            size_t nt = sizes[j], nm = 10000-nt;
            struct result args = args_test(p,n,ht_class_data,nt,type_slots,nm,arena,&second);
            struct result one = m.left == UINT64_MAX ? m :
                model(p+(n-m.left),m.left,nm);
            struct result two = one.left == UINT64_MAX ? one :
                model(p+(n-one.left),one.left,nm);
            if (two.left == 0) {
                assert(args.left == type_slots[nt-1-m.distance]);
                assert(args.distance == arena[nm-1-one.distance]);
                assert(second == arena[nm-1-two.distance]);
            } else assert(args.left == UINT64_MAX);
        }
        if (r.left != UINT64_MAX) {
            assert(r.left < n && r.distance < sizes[j]);
            assert(r.distance == m.distance);
        }
    }
}

int main(void) {
    for (size_t j = 0; j < 10000; ++j) type_slots[j] = j+1;
    for (size_t j = 0; j < 10000; ++j) arena[j] = UINT64_MAX - j;
    size_t size = sysconf(_SC_PAGESIZE);
    unsigned char *base = mmap(NULL, 2 * size, PROT_READ | PROT_WRITE,
                              MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    assert(base != MAP_FAILED);
    unsigned char *end = base + size;
    assert(mprotect(end, size, PROT_NONE) == 0);
    check(end,0);
    for (unsigned i = 0; i < 65536; ++i) {
        end[-2] = i >> 8;
        end[-1] = i;
        check(end-2,2);
        if (i < 256) check(end-1,1);
    }
    for (unsigned i = 0; i < 65536; ++i) {
        memcpy(end-5,"!!fun",5);
        end[-5] = i >> 8;
        end[-4] = i;
        check(end-5,5);
    }
    const char *mutations[] = {"0bool","0ind","2!!fun","2 0 1fun","2@-1 fun"};
    for (size_t i = 0; i < sizeof mutations / sizeof *mutations; i++) {
        size_t n = strlen(mutations[i]);
        for (size_t j = 0; j < n; ++j)
            for (unsigned c = 0; c < 256; ++c) {
                memcpy(end-n,mutations[i],n);
                end[-(int)n+(int)j] = c;
                check(end-n,n);
            }
    }
    const char *cases[] = {"02!!fun","20!fun","2  !!fun","2!-1fun","2-2-1fun","2 1 1 fun",
                           "2@!fun","2 0 1fun","2!!fun ","0BOOL","0ind ","0b","2!!ind","!!fun","@!fun","!@fun","0 1fun","-1 -2 fun","1-1fun",
                           "!@Fun","!!foo","!!fun!","!@ fun","!-1  fun","!!!","!@#","0 2 -1","0 2 -1!","!-1 0 ","!-1 0  ","!@-3","8OG-B)!", "FVVVVVVVVVVVV", "-FVVVVVVVVVVVV", "G000000000000",
                           "-G000000000000", "-01", "-1 2", "0 1", "1  ", "-V\n", "-!3",
                           "000000000000000000000V", " F", "! X", "-0 "};
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        size_t n = strlen(cases[i]);
        memcpy(end-n,cases[i],n);
        for (size_t k = 1; k <= n; ++k) check(end-k,k);
    }
    uint32_t seed = 559;
    for (unsigned i = 0; i < 100000; ++i) {
        size_t len = i % 23 + 1;
        unsigned char *p = end-len;
        for (size_t j = 0; j < len; ++j) {
            seed = seed * 1664525u + 1013904223u;
            unsigned char c = seed >> 24;
            p[j] = c < 224 ? "0123456789ABCDEFGHIJKLMNOPQRSTUV"[c%32] : c;
        }
        if (i & 1) p[0] = '-';
        check(p,len);
    }
    assert(munmap(base, 2 * size) == 0);
    puts("PASS: ID decoder, absolute slots, mixed arena pairs, single, pair, pure type constructors and exact three-ID payloads, guard page, 12 arena sizes, all byte pairs and seeded inputs");
}
