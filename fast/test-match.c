/* Separate tests for the matcher and its final capture guard. */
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

enum { DEEP = 100000, CAP = 2*DEEP + 64 };
static knode nodes[CAP];
static k32 types[CAP];
static k64 work[CAP];
static kmatch *s;
static unsigned cases;

static void reset(void) {
  ++s->stamp;
  s->active = 1;
  s->values = s->binders = 0;
  s->nbinders = s->nvalues = 0;
}
static void app(k32 i, k32 f, k32 x) {
  nodes[i] = (knode){0x60000000u | f, x, nodes[f].bl | nodes[x].bl};
}
static void abs_node(k32 i, k32 v, k32 t) {
  nodes[i] = (knode){0x80000000u | v, t, nodes[t].bl};
}
static void check(k32 p, k32 t, k64 answer) {
  assert(ht_bin_match(nodes, types, s, p, t, work) == answer);
  ++cases;
}
/* Compare all partial maps from four variables to twelve values against
 * exact sets of free variables. Variables 1 and 3 share a filter bit. */
static void captures(void) {
  unsigned n = 0;
  static const unsigned fv[13] = {0, 1, 2, 4, 8, 1, 2, 6, 1, 2, 2, 5, 6};
  nodes[3].bl = nodes[1].bl;
  for (k32 i=5; i<=12; ++i)
    if (nodes[i].bl & 4) nodes[i].bl |= nodes[3].bl;
  for (unsigned d=0; d<13*13*13*13; ++d) {
    unsigned code = d;
    reset();
    s->active = 0;
    for (unsigned i=1; i<=4; ++i) {
      k32 t = code % 13;
      code /= 13;
      if (!t) continue;
      s->slots[i] = (kval){s->stamp, t};
      s->bound[s->nvalues++] = i;
      s->active |= nodes[i].bl;
      s->values |= nodes[t].bl;
    }
    for (unsigned set=0; set<16; ++set) {
      s->nbinders = 0;
      s->binders = 0;
      k64 want = 1;
      for (unsigned i=1; i<=4; ++i) {
        if (!(set & (1u << (i-1)))) continue;
        s->passed[s->nbinders++] = i;
        s->binders |= nodes[i].bl;
        for (unsigned j=0; j<s->nvalues; ++j) {
          k32 x = s->bound[j], t = s->slots[x].m;
          if (i == x ? t != i : !!(fv[t] & (1u << (i-1)))) want = 0;
        }
      }
      assert(ht_bin_capture(nodes, s, work) == want);
      ++n;
    }
  }
  reset();
  s->binders = 1;
  s->nbinders = 16384;
  s->passed[0] = 1;
  for (k32 i=1; i<s->nbinders; ++i) s->passed[i] = 3;
  s->slots[1] = (kval){s->stamp, 2};
  s->nvalues = 1;
  s->bound[0] = 1;
  s->values = nodes[2].bl;
  assert(!ht_bin_capture(nodes, s, work));
  s->nbinders = 1;
  s->slots[1].m = 1;
  s->nvalues = 65536;
  for (k32 i=0; i<s->nvalues; ++i) s->bound[i] = 1;
  s->values = 1;
  assert(ht_bin_capture(nodes, s, work));
  printf("binary capture guard passed %u maps and binder sets plus two capacity tests\n", n);
}
int main(void) {
  s = mmap(NULL, sizeof(*s), PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
  assert(s != MAP_FAILED);
  for (k32 i=1; i<=4; ++i) {
    nodes[i] = (knode){0x20000000u | i, i, 1ull << (i-1)};
    types[i] = i == 4 ? 2 : 1;
  }
  app(5, 1, 1);
  app(6, 2, 2);
  app(7, 2, 3);
  abs_node(8, 3, 5);
  abs_node(9, 3, 6);
  abs_node(10, 4, 6);
  reset();
  check(1, 4, 0);
  assert(!s->nvalues);
  check(1, 2, 1);
  check(1, 2, 1);
  check(1, 3, 2);
  assert(s->nvalues == 1 && s->bound[0] == 1 && s->values == 2);
  assert(s->slots[1].st == s->stamp && s->slots[1].m == 2);
  check(3, 3, 1);
  check(3, 2, 2);
  reset();
  check(5, 6, 1);
  check(5, 1, 0);
  check(5, 9, 0);
  reset();
  check(5, 7, 2);
  assert(s->nvalues == 1 && s->slots[1].m == 2);
  reset();
  check(8, 9, 1);
  assert(s->nbinders == 1 && s->passed[0] == 3 && s->binders == 4);
  check(8, 10, 2);
  check(8, 7, 2);
  app(11, 3, 1);
  app(12, 3, 2);
  reset();
  work[0] = 0xfedcba9876543210ull;
  check(11, 12, 1);
  assert(s->slots[1].m == 2 && work[0] == 0xfedcba9876543210ull);
  reset();
  app(13, 1, 2);
  check(5, 13, 2);  /* identical function, but its variable is active */
  assert(s->slots[1].st == s->stamp && s->slots[1].m == 1);
  reset();
  s->nvalues = 65535;
  check(1, 2, 1);
  assert(s->nvalues == 65536 && s->bound[65535] == 1);
  s->active |= 2;
  check(2, 3, 0);
  reset();
  s->nbinders = 16383;
  check(8, 9, 1);
  assert(s->nbinders == 16384 && s->passed[16383] == 3);
  check(8, 9, 0);
  k32 p = 1, q = 2;
  for (k32 i=32; i<32+2*DEEP; i+=2) {
    app(i, p, 3);
    app(i+1, q, 3);
    p = i;
    q = i+1;
  }
  reset();
  check(p, q, 1);
  nodes[q].b = 2;
  check(p, q, 2);
  printf("binary fast match passed %u queries\n", cases);
  captures();
}
