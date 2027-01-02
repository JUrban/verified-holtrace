/* Compare every pair in a small shared graph against binder depths.
 * A second, very deep graph checks the iterative path independently. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef struct { u32 head, arg; u64 mask; } node;
extern u64 ht_bin_alpha(const node *, const u32 *, u64, u64, u64 *);

enum { NV = 8, N = 504, DEEP = 100000, CAP = N + 2*DEEP + 1 };
static node nodes[CAP];
static u32 types[CAP], fv[N+1], env[2][NV+1];
static u64 work[2*CAP];
static unsigned cases;

static u64 bit(u32 i) { return 1ull << (i % 2 ? 63 : 0); }
static u64 summary(u32 set) {
  u64 bits = 0;
  for (u32 j=1; j<=NV; ++j) if (set & (1u << j)) bits |= bit(j);
  return bits;
}
static void app(u32 i, u32 x, u32 y) {
  nodes[i] = (node){0x60000000u | x, y, nodes[x].mask | nodes[y].mask};
  fv[i] = fv[x] | fv[y];
}
static void bind(u32 i, u32 x, u32 y, int keep) {
  fv[i] = fv[y] & ~(1u << x);
  nodes[i] = (node){0x80000000u | x, y, keep ? nodes[y].mask : summary(fv[i])};
}
static int same(u32 i, u32 j, u32 depth) {
  node a = nodes[i], b = nodes[j];
  if ((a.head ^ b.head) >> 29) return 0;
  u32 x = a.head & 0x7ffffff, y = b.head & 0x7ffffff;
  switch (a.head >> 29) {
  case 1:
    return env[0][i] || env[1][j] ? env[0][i] == env[1][j] : i == j;
  case 2:
    return i == j;
  case 3:
    return same(x, y, depth) && same(a.arg, b.arg, depth);
  default: {
    if (types[x] != types[y]) return 0;
    u32 l = env[0][x], r = env[1][y];
    env[0][x] = env[1][y] = depth;
    int ok = same(a.arg, b.arg, depth+1);
    env[0][x] = l;
    env[1][y] = r;
    return ok;
  }
  }
}
static void check(u32 i, u32 j, int ok) {
  assert(ht_bin_alpha(nodes, types, i, j, work) == (u64)ok);
  ++cases;
}
static u32 draw(u32 n) {
  static u32 state = 0x4470;
  state ^= state << 13;
  state ^= state >> 17;
  state ^= state << 5;
  return state % n + 1;
}
int main(void) {
  memset(work, 0xff, sizeof(work));
  for (u32 i=1; i<=NV; ++i) {
    nodes[i] = (node){0x20000000u | i, i-1, bit(i)};
    types[i] = i <= 4 ? 1 : 2;
    fv[i] = 1u << i;
  }
  nodes[9] = (node){0x40000000u, 0, 0};
  for (u32 i=1; i<=NV; ++i) bind(9+i, i, i, i%2);
  bind(18, 2, 1, 0);  /* same leaf, different binding */
  bind(19, 1, 18, 0);
  bind(20, 1, 10, 0); /* same names, different shadowing */
  bind(21, 2, 10, 0);
  app(22, 10, 1);
  app(23, 11, 1);     /* pop the renamed pair before comparing free 1 */
  app(24, 11, 2);
  for (u32 i=25; i<=N; ++i) {
    u32 x = draw(i-1), y = draw(i-1);
    if (draw(2) == 1) app(i, x, y);
    else bind(i, x % NV + 1, y, draw(2) == 1);
  }
  for (u32 i=1; i<=N; ++i)
    for (u32 j=1; j<=N; ++j) check(i, j, same(i, j, 1));
  u32 p = 1, q = 2;
  for (u32 i=N+1; i<CAP; i+=2) {
    nodes[i]   = (node){0x80000003u, p, bit(1)};
    nodes[i+1] = (node){0x80000004u, q, bit(2)};
    p = i;
    q = i+1;
  }
  check(p, q, 0);
  nodes[p].head = 0x80000001u;
  nodes[q].head = 0x80000002u;
  check(p, q, 1);
  printf("binary alpha comparison passed %u queries\n", cases);
}
