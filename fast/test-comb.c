/* Differential check of the actual linked guard and constructor. Exercise
 * both sides of each allocation boundary without committing entire arrays. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef struct { u32 head, arg; u64 mask; } node;
typedef struct { u32 op, arity, left, right; } type;

extern u64 ht_bin_comb(node *, u32 *, const type *, u64, u64, u64);

enum { FIRST = 1u << 22, LIMIT = 1u << 27 };
#define PER (1u << 31)
static node *nodes;
static u32 *types;
static const type rows[] = {{0}, {4,2,2,3}, {4,2,1,1}, {0}};
static unsigned cases;

static int live(u32 i, u32 n, u32 p) {
  return (i && i < n) || (FIRST <= i && i < p);
}

static void trial(u32 n, u32 p, u32 x, u32 w) {
  u32 y = w & ~PER, perm = w >> 31, z = perm ? p : n;
  int ok = live(x, n, p) && live(y, n, p) &&
           (perm ? x >= FIRST && y >= FIRST && p < LIMIT - 64 : n < FIRST - 64);
  u64 ends = n | ((u64)p << 32);
  ++cases;
  if (!ok) {
    /* Invalid references must be rejected before the first table access. */
    assert(!ht_bin_comb(NULL, NULL, NULL, x, w, ends));
    return;
  }
  nodes[x].mask = 1;
  nodes[y].mask = 1ull << 63;
  nodes[z] = (node){17,18,19};
  types[z] = 20;
  types[y] = 2;
  types[x] = 0;
  assert(!ht_bin_comb(nodes, types, rows, x, w, ends));
  types[x] = 1;
  if (x != y) types[y] = 3;
  assert(!ht_bin_comb(nodes, types, rows, x, w, ends));
  assert(nodes[z].head == 17 && nodes[z].arg == 18 && nodes[z].mask == 19 && types[z] == 20);
  if (x == y) return;
  types[y] = 2;
  assert(ht_bin_comb(nodes, types, rows, x, w, ends) == 1);
  assert(nodes[z].head == (x | 0x60000000u) && nodes[z].arg == y);
  assert(nodes[z].mask == (1ull << 63 | 1) && types[z] == 3);
}

int main(void) {
  nodes = mmap(NULL, LIMIT * sizeof *nodes, PROT_READ|PROT_WRITE,
               MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
  types = mmap(NULL, LIMIT * sizeof *types, PROT_READ|PROT_WRITE,
               MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0);
  assert(nodes != MAP_FAILED && types != MAP_FAILED);
  u32 ns[] = {1, 4, FIRST-65, FIRST-64};
  u32 ps[] = {FIRST, FIRST+3, LIMIT-65, LIMIT-64};
  for (int i=0; i<4; ++i) for (int j=0; j<4; ++j) {
    u32 n = ns[i], p = ps[j];
    u32 ids[] = {0, 1, 2, n-1, n, FIRST-1, FIRST, p-1, p, LIMIT, PER-1, UINT32_MAX};
    for (unsigned a=0; a<sizeof ids / sizeof *ids; ++a)
      for (unsigned b=0; b<sizeof ids / sizeof *ids; ++b) {
        trial(n, p, ids[a], ids[b]);
        trial(n, p, ids[a], ids[b] | PER);
      }
  }
  printf("binary COMB passed %u boundary cases\n", cases);
}
