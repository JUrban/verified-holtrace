/* Test stamp overflow and compare the assembly initializer on the two
   live intervals with a direct typed-variable check. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
typedef uint32_t k32;
typedef uint64_t k64;
typedef struct { k32 a, b; k64 bl; } knode;
typedef struct { k32 st, m; } kval;
#define MAXI (1u << 27)
#include "match.h"

enum { BASE = 1u << 22, N = 5, P = BASE + 4 };
static knode nodes[P];
static k32 types[P];
static const k64 ends = N | ((k64)P << 32);
static int live(k32 i) { return (0 < i && i < N) || (BASE <= i && i < P); }

int main(void) {
  kmatch *s = mmap(0, sizeof(*s), PROT_READ|PROT_WRITE, MAP_ANONYMOUS|MAP_PRIVATE, -1, 0);
  assert(s != MAP_FAILED);
  const k32 probe[] = {0, 1, 2, 3, 4, N, BASE-1, BASE, BASE+1, BASE+2, BASE+3,
                       P, MAXI-1, MAXI, 0x80000001u, UINT32_MAX};
  const unsigned count = sizeof(probe) / sizeof(*probe);
  unsigned good = 0;
  for (unsigned a = 0; a < count; ++a) {
    k32 i = probe[a];
    if (!live(i)) continue;
    nodes[i] = (knode){((i & 3) << 29) | 9, i, 1ul << (a+1)};
    types[i] = i & 1;
  }
  for (unsigned a = 0; a < count; ++a) for (unsigned b = 0; b < count; ++b) {
    k32 i = probe[a], j = probe[b];
    k64 init = UINT64_C(1) << 63;
    k32 st = s->stamp + 1;
    assert(ht_bin_begin(s, init) == st && s->stamp == st);
    assert(s->active == init && !s->values && !s->binders && !s->nvalues && !s->nbinders);
    int ok = live(i) && live(j) && nodes[i].a >> 29 == 1 && types[i] == types[j];
    assert(ht_bin_pair(nodes, types, s, i, j, ends) == (k64)ok);
    if (!ok) continue;
    assert(s->slots[i].st == st && s->slots[i].m == j && s->nvalues == 1 && s->bound[0] == i);
    assert(s->active == (init | nodes[i].bl) && s->values == nodes[j].bl);
    ++good;
  }
  assert(good > 0);
  assert(ht_bin_begin(s, 0));
  for (unsigned k = 0; k < 65536; ++k) {
    k32 j = (k & 1) ? 3 : BASE+1;
    assert(ht_bin_pair(nodes, types, s, 1, j, ends));
    assert(s->slots[1].m == j && s->bound[k] == 1);
  }
  assert(!ht_bin_pair(nodes, types, s, 1, 1, ends));
  s->stamp = UINT32_MAX-1;
  assert(ht_bin_begin(s, 1) == UINT32_MAX && s->slots[1].st != s->stamp);
  assert(!ht_bin_begin(s, 2) && s->stamp == UINT32_MAX);
  printf("begin and pairs: %u boundary cases (%u accepted), 65536 repeated assignments, stamp wrap\n",
         count*count, good);
  munmap(s, sizeof(*s));
}
