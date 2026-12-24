/* Untrusted producer storage. Keys are sequences of integers only.
 * Keep no pointers into the OCaml heap across calls. On a bucket hit
 * compare the whole vector, including length and order of hypotheses. */
#include <caml/mlvalues.h>
#include <caml/fail.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct table {
    uint32_t *head, *words;
    size_t buckets, count, used, capacity;
};
static struct table terms, sequents;

/* Offset 0 is reserved. At each other offset store next, id, n, key[n]. */
static uint64_t mix(uint64_t x) {
    x ^= x >> 32;
    x *= UINT64_C(0xd6e8feb86659fd93);
    return x ^ (x >> 32);
}

static uint64_t hash(const uint32_t *key, size_t n) {
    uint64_t h = n;
    for (size_t j=0; j<n; ++j) h = mix(h + key[j]);
    return h;
}

static void grow(struct table *t) {
    size_t size = t->buckets ? t->buckets * 2 : 65536;
    uint32_t *heads = calloc(size, sizeof(*heads));
    if (!heads) caml_raise_out_of_memory();
    for (size_t off=1; off<t->used; ) {
        uint32_t *entry = t->words + off;
        size_t b = hash(entry+3,entry[2]) & (size-1);
        entry[0] = heads[b];
        heads[b] = off;
        off += 3 + entry[2];
    }
    free(t->head);
    t->head = heads;
    t->buckets = size;
    if (!t->used) t->used = 1;
}

static value index_key(struct table *t, const uint32_t *key, size_t n, value fresh) {
    if (t->count == 2*t->buckets) grow(t);
    size_t b = hash(key,n) & (t->buckets-1);
    for (uint32_t off=t->head[b]; off; off=t->words[off]) {
        const uint32_t *e = t->words + off;
        if (e[2] == n && !memcmp(key,e+3,n*sizeof(*key)))
            return Val_long(e[1]);
    }
    if (Long_val(fresh) < 0) return Val_long(-1);
    size_t end = t->used + n + 3;
    if (end > UINT32_MAX || Long_val(fresh) > UINT32_MAX)
        caml_failwith("export index exhausted");
    if (end > t->capacity) {
        size_t size = t->capacity ? 2*t->capacity : 65536;
        while (size < end) size *= 2;
        uint32_t *p = realloc(t->words,size*sizeof(*p));
        if (!p) caml_raise_out_of_memory();
        t->words = p;
        t->capacity = size;
    }
    uint32_t *e = t->words + t->used;
    e[0] = t->head[b];
    e[1] = Long_val(fresh);
    e[2] = n;
    memcpy(e+3,key,n*sizeof(*key));
    t->head[b] = t->used;
    t->used = end;
    ++t->count;
    return fresh;
}

static uint32_t checked(value v) {
    if (Long_val(v)<0 || Long_val(v)>UINT32_MAX)
        caml_failwith("export key out of range");
    return Long_val(v);
}

CAMLprim value ht_pair(value tag, value left, value right, value fresh) {
    uint32_t key[] = {checked(tag),checked(left),checked(right)};
    return index_key(&terms,key,3,fresh);
}

CAMLprim value ht_sequent(value xs, value fresh) {
    static uint32_t *key;
    static size_t capacity;
    size_t n = 0;
    for (; xs != Val_emptylist; xs=Field(xs,1)) {
        if (n == capacity) {
            size_t size = capacity ? 2*capacity : 64;
            uint32_t *p = realloc(key,size*sizeof(*p));
            if (!p) caml_raise_out_of_memory();
            capacity = size;
            key = p;
        }
        key[n++] = checked(Field(xs,0));
    }
    if (!n) caml_failwith("empty export sequent");
    return index_key(&sequents,key,n,fresh);
}
