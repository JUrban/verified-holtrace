/* Differential tests against free-variable sets computed bottom up.
 * Variables intentionally share filter bits. References are acyclic,
 * including edges to earlier terms containing the same binders. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef struct { u32 head, arg; u64 mask; } node;
extern u64 ht_bin_seek(const node *, u64, u64, u64, u64, u32 *);

enum { NV = 8, N = 2048, DEEP = 100000 };
static node nodes[N+DEEP+3];
static u32 free_set[N+DEEP+3];
static u32 work[DEEP+N+3]; /* more than the maximum path of this graph */
static unsigned cases;

static u64 mask(u32 i) {
  return 1ull << ((i % 3) * 31);
}
static u64 summary(u32 set) {
  u64 bits = 0;
  for (u32 j=1; j<=NV; ++j) if (set & (1u << j)) bits |= mask(j);
  return bits;
}
static void app(u32 i, u32 x, u32 y) {
  nodes[i] = (node){0x60000000u | x, y, nodes[x].mask | nodes[y].mask};
  free_set[i] = free_set[x] | free_set[y];
}
static void bind_var(u32 i, u32 x, u32 y, int keep) {
  free_set[i] = free_set[y] & ~(1u << x);
  nodes[i] = (node){0x80000000u | x, y, keep ? nodes[y].mask : summary(free_set[i])};
}
static void check(u32 i) {
  u32 set = free_set[i];
  assert(ht_bin_seek(nodes, i, ~0ull, 0, 0, work) == !!set);
  ++cases;
  for (u32 j=1; j<=NV; ++j) {
    u32 bit = 1u << j;
    assert(ht_bin_seek(nodes, i, mask(j), 0, j, work) == !!(set & bit));
    assert(ht_bin_seek(nodes, i, mask(j), j, 0, work) == !!(summary(set & ~bit) & mask(j)));
    cases += 2;
  }
}
static u32 sample(u32 n) {
  static u32 state = 0x3175;
  state ^= state << 13;
  state ^= state >> 17;
  state ^= state << 5;
  return state % n + 1;
}
int main(void) {
  for (u32 i=1; i<=NV; ++i) {
    nodes[i] = (node){0x20000000u | i, i-1, mask(i)};
    free_set[i] = 1u << i;
  }
  nodes[NV+1] = (node){0x40000000u, 0, 0};
  bind_var(10, 1, 1, 1);
  app(11, 10, 1);
  app(12, 1, 4);
  bind_var(13, 1, 12, 1);
  bind_var(14, 4, 13, 1);
  for (u32 i=15; i<=N; ++i) {
    u32 x = sample(i-1), y = sample(i-1);
    if (sample(2) == 1) app(i, x, y);
    else bind_var(i, x % NV + 1, y, sample(2) == 1);
  }
  for (u32 i=1; i<=N; ++i) check(i);
  u32 root = 1;
  for (u32 i=N+1; i<=N+DEEP; ++i) {
    bind_var(i, 2, root, 1);
    root = i;
  }
  check(root);
  bind_var(root+1, 1, root, 1);
  check(root+1);
  printf("binary free-variable search passed %u queries\n", cases);
}
