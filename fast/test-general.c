/* Check the native retry without going through the driver. The independent
 * oracle for a variable body looks up the closest of both binder names. */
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
extern k64 ht_bin_general(const knode *, const k32 *, k64, k64, void *, k64);
enum { DEEP = 100000, CAP = 2*DEEP+64 };
static knode nodes[CAP];
static k32 types[CAP];
static k64 work[CAP];
static struct { void *scratch; kmatch *book; k64 frames[CAP]; } path;
static unsigned cases;

static void reset(void) {
  kmatch *s = path.book;
  ++s->stamp;
  s->active = 1;
  s->values = s->binders = 0;
  s->nbinders = s->nvalues = 0;
}
static void app(k32 i, k32 f, k32 x) {
  nodes[i] = (knode){0x60000000u | f, x, nodes[f].bl | nodes[x].bl};
  types[i] = 1;
}
static void bind(k32 i, k32 v, k32 t) {
  nodes[i] = (knode){0x80000000u | v, t, nodes[t].bl};
  types[i] = 1;
}
static void check(k32 p, k32 t, k64 answer) {
  k64 result = ht_bin_general(nodes, types, p, t, path.frames, path.book->active);
  if (result != answer) fprintf(stderr, "query %u, %u -> %u, wanted %u, got %u\n",
      cases, p, t, (unsigned)answer, (unsigned)result);
  assert(result == answer);
  ++cases;
}
static k32 depth(k32 x, k32 a, k32 b) {
  return x == b ? 1 : x == a ? 2 : 0;
}
int main(void) {
  kmatch *s = mmap(NULL, sizeof(*s), PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
  assert(s != MAP_FAILED);
  path.book = s;
  path.scratch = work;
  for (k32 i=1; i<=5; ++i) {
    nodes[i] = (knode){0x20000000u | i, i, 1ull << ((i-1)%2)};
    types[i] = i == 5 ? 2 : 1;
  }
  for (k32 code=0; code<4096; ++code) {
    k32 a=1+(code&3), b=1+((code>>2)&3), x=1+((code>>4)&3);
    k32 c=1+((code>>6)&3), d=1+((code>>8)&3), y=1+((code>>10)&3);
    bind(6, b, x);
    bind(7, a, 6);
    bind(8, d, y);
    bind(9, c, 8);
    k32 l=depth(x,a,b), r=depth(y,c,d);
    reset();
    check(7, 9, l || r ? l == r : (x == y || (nodes[x].bl & s->active)));
    assert(s->nbinders == 0);
    if (l && l == r) assert(s->nvalues == 0);
  }
  nodes[6] = (knode){0x40000001u, 0, 0};
  nodes[7] = (knode){0x40000002u, 0, 0};
  reset();
  check(6, 6, 1);
  check(6, 7, 0);
  check(1, 5, 0);
  bind(8, 2, 2);
  bind(9, 3, 3);
  bind(10, 3, 2);
  reset();
  check(1, 8, 1);
  check(1, 9, 1);
  check(1, 10, 0);
  assert(s->nvalues == 1 && s->slots[1].m == 8);
  bind(11, 3, 1);
  bind(12, 2, 8);  /* candidate's inner binder hides the outer one */
  bind(13, 2, 10);
  app(14, 6, 2);
  bind(15, 2, 14);
  reset();
  check(11, 12, 1);
  reset();
  check(11, 13, 0);
  reset();
  check(11, 15, 0);
  bind(16, 5, 8);
  check(11, 16, 0);
  app(17, 1, 1);
  app(18, 8, 9);
  app(19, 8, 10);
  reset();
  check(17, 18, 1);
  check(17, 19, 0);
  k32 p=1, q=3;
  for (k32 i=32; i<32+2*DEEP; i+=2) {
    if (i & 2) { app(i, p, 6); app(i+1, q, 6); }
    else { bind(i, 3, p); bind(i+1, 2, q); }
    p=i;
    q=i+1;
  }
  reset();
  check(p, q, 1);
  assert(s->nvalues == 1 && s->slots[1].m == 3);
  nodes[33].b=2;
  reset();
  check(p, q, 0);
  printf("binary general match passed %u queries\n", cases);
}
