/* The binder bit is removed only when no other free variable has it. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
typedef uint32_t u32;
typedef uint64_t u64;
typedef struct { u32 head, arg; u64 mask; } node;
typedef struct { u32 op, arity, left, right; } type;
extern u64 ht_bin_abs(node *, u32 *, const type *, u64, u64, u64, u64, u32 *);

static node nodes[] = {
  {0}, {0x20000000,0,1}, {0x20000001,1,1}, {0x20000002,2,2},
  {0x60000001,2,1}, {0x60000001,3,3}, {0x80000002,4,1}, {0}
};
static u32 types[] = {0,0,0,0,0,0,0,0}, work[32];
static const type rows[] = {{0}, {4,2,0,0}, {4,2,1,0}, {4,2,0,1}};

static u64 trial(u32 x, u32 y, u32 k, u32 *buf) {
  nodes[7] = (node){9,10,11};
  types[7] = 12;
  u64 ok = ht_bin_abs(nodes, types, rows, x, y, (1ull << 54) | 7, (4ull << 32) | k, buf);
  if (!ok) {
    assert(nodes[7].head == 9 && nodes[7].arg == 10 && nodes[7].mask == 11 && types[7] == 12);
    return 0;
  }
  assert(ok == 1 && nodes[7].head == (x | 0x80000000u));
  assert(nodes[7].arg == y && types[7] == (k & 0x7fffffffu));
  return 1;
}
int main(void) {
  assert(!trial(0, 1, 1, NULL));
  assert(!trial(1, 7, 1, NULL));
  assert(!trial(4, 1, 1, NULL));
  assert(!trial(1, 1, 0, NULL));
  assert(!trial(1, 1, 2, NULL));
  assert(!trial(1, 1, 3, NULL));
  assert(!trial(1, 1, 4, NULL));
  assert(!trial(1, 1, 0xffffffffu, NULL));
  assert(trial(1, 1, 1, work) && nodes[7].mask == 0);
  assert(trial(1, 1, 0x80000001u, NULL) && nodes[7].mask == 1);
  assert(trial(1, 2, 1, work) && nodes[7].mask == 1);
  assert(trial(1, 3, 1, NULL) && nodes[7].mask == 2);
  assert(trial(1, 4, 1, work) && nodes[7].mask == 1);
  assert(trial(1, 5, 1, work) && nodes[7].mask == 2);
  assert(trial(1, 6, 1, work) && nodes[7].mask == 0);
  puts("binary ABS passed tag, type, scope and filter cases");
}
