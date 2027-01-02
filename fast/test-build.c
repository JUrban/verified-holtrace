/* Requests deliberately checked outside the builder. The machine may
 * resume only with the checked candidate and the saved caller stack. */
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
#include "build.h"
#define NB (1u << 22)
#define P (1u << 31)
#define APP 0x60000000u
#define VAR 0x20000000u
#define NIL 0x40000000u
enum { DEEP = 100000 };
static k64 work[DEEP + 8], hints[DEEP / 32 + 1];
static k32 keys[2];
static knode *nodes;
static k32 *types;
static kbuilder c;
static kmatch *s;
static unsigned calls;
static void *area(size_t n) {
  void *p = mmap(0, n, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
  assert(p != MAP_FAILED);
  return p;
}
static k64 step(k32 p) {
  ++calls;
  return ht_bin_build(nodes, types, s, p, &c, work);
}
static void reset(k64 bits) {
  c = (kbuilder){.next = {12,NB+6}, .ref = keys, .rend = keys+2,
                 .hint = hints, .hend = hints+1};
  hints[0] = bits;
  ++s->stamp;
  s->binders = 0;
  s->nbinders = 0;
  s->nvalues = 1;
  s->bound[0] = NB;
  s->slots[NB] = (kval){s->stamp, NB+1};
  s->active = 1;
  s->values = 2;
}
int main(void) {
  nodes = area(sizeof(*nodes)*MAXI);
  types = area(sizeof(*types)*MAXI);
  s = area(sizeof(*s));
  nodes[NB] = (knode){VAR, NB, 1};
  nodes[NB+1] = (knode){VAR|1, NB+1, 2};
  nodes[NB+2] = (knode){NIL, 0, 0};
  nodes[NB+3] = (knode){APP|(NB+2), NB, 1};
  nodes[NB+4] = (knode){P|(NB+1), NB+3, 1};
  nodes[NB+5] = (knode){APP|(NB+2), NB+1, 2};
  nodes[1] = (knode){APP|(NB+3), NB+3, 1};
  types[NB+3] = types[NB+5] = 3;
  types[NB+4] = 4;
  types[1] = 5;
  reset(0);
  assert(step(NB+2) == NB+2 && c.hint == hints);
  assert(step(NB) == NB+1 && c.hint == hints);
  assert(step(NB+4) == 13 && c.left == 30);
  assert(nodes[12].a == (APP|(NB+2)) && nodes[12].b == NB+1 && nodes[12].bl == 2);
  assert(nodes[13].a == (P|(NB+1)) && nodes[13].b == 12 && nodes[13].bl == 2);
  assert(types[13] == 4 && types[12] == 3 && c.next[0] == 14);
  assert(s->nbinders == 1 && s->passed[0] == NB+1 && s->binders == 2);
  assert(!ht_bin_capture(nodes, s, work));
  reset(5);
  assert(step(NB+4) == NB+7 && c.next[1] == NB+8 && c.next[0] == 12);
  assert(nodes[NB+7].b == NB+6);
  reset(1);
  assert(!step(NB+4)); /* temporary body in persistent abstraction */
  reset(0);
  s->nbinders = 16384;
  assert(!step(NB+4));
  reset(0);
  c.next[0] = NB-64;
  assert(!step(NB+3));
  reset(1);
  c.next[1] = MAXI-64;
  assert(!step(NB+3));
  reset(0);
  c.hend = hints;
  assert(!step(NB+3));
  reset(2);
  c.rend = keys;
  assert(!step(NB+3));
  for (k32 i=0; i<6; ++i) {
    reset(2);
    keys[0] = (k32[]){0,12,NB-1,NB+6,~0u,NB+4}[i];
    assert(!step(NB+3)); /* zero, three gaps, large ID, wrong type */
  }
  reset(2u*4+3u*16);
  keys[0] = keys[1] = NB+5;
  k64 request = ((k64)(NB+3)<<32) | (NB+5);
  assert(step(1) == request && c.depth == 1 && c.ref == keys+1);
  assert(step(P|(NB+5)) == request && c.depth == 1 && c.ref == keys+2);
  assert(step(P|(NB+5)) == 12 && nodes[12].a == (APP|(NB+5)) && nodes[12].b == NB+5);
  reset(0);
  s->nvalues = 0;
  s->slots[NB].st--;
  assert(step(NB+3) == (((k64)NB<<32)|NB) && c.depth == 1);
  assert(ht_bin_match(nodes, types, s, NB, NB, work+4) == 1);
  assert(step(P|NB) == 12 && nodes[12].b == NB);
  reset(0);
  k32 p = NB;
  for (k32 i=0; i<DEEP; ++i) {
    nodes[i+12] = (knode){APP|p, NB+2, 1};
    p = i+12;
  }
  c.next[0] += DEEP;
  c.hend = hints + DEEP/32;
  assert(step(p) == p+DEEP && c.next[0] == 12+2*DEEP && !c.left);
  for (k32 i=0; i<DEEP; ++i) {
    k32 child = i ? p+i : NB+1;
    knode n = nodes[p+i+1];
    assert(n.a == (APP|child) && n.b == NB+2 && n.bl == 2);
  }
  printf("binary builder passed %u calls including %u deep applications\n", calls, DEEP);
}
