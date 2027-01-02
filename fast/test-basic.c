/* First three theorem-producing handlers, including their private
   equation inspection and publication paths. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
typedef uint32_t k32;
typedef uint64_t k64;
typedef struct { k32 a, b; k64 bl; } knode;
typedef struct { k32 l, r, h, x; } kthm;
extern k64 ht_bin_basic(const knode *, const k32 *, kthm *, k64, k64, k64);
enum { BASE = 1u << 22, N = 10, P = BASE+1 };
static knode nodes[P];
static k32 types[P];
static kthm *a;
static unsigned count;
static void check(k32 op, k32 i, k32 ar, k32 l, k32 r, k32 h) {
  k32 z = ar ? BASE : 0;
  a[z] = (kthm){0};
  k64 ok = ht_bin_basic(nodes, types, a, ((k64)op<<32)|i, ((k64)P<<32)|N, ((k64)ar<<32)|z);
  assert(ok == (l != 0));
  assert(a[z].l == l && a[z].r == r && a[z].h == h);
  count++;
}
int main(void) {
  const size_t size = sizeof(*a)*P;
  a = mmap(0, size, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
  assert(a != MAP_FAILED);
  nodes[1].a = 0x40000001;
  nodes[2].a = 0x20000003;
  nodes[3].a = 0x20000004;
  nodes[4] = (knode){0x60000001, 2, 0};
  nodes[5] = (knode){0x60000004, 3, 0};
  nodes[6] = (knode){0x80000002, 5, 0};
  nodes[7] = (knode){0x60000006, 2, 0};
  nodes[8] = (knode){0x60000006, 3, 0};
  nodes[9] = (knode){0x60000003, 2, 0};
  nodes[BASE].a = 0x20000008;
  types[1] = types[4] = types[6] = 1;
  check(9,1,0,1,1,0);
  check(9,5,0,5,5,0);
  check(9,BASE,1,BASE,BASE,0);
  check(10,2,0,2,0,0x80000002);
  check(10,5,0,2,3,0x80000005);
  check(10,BASE,1,BASE,0,0x80000000|BASE);
  check(11,7,0,7,5,0);
  check(10,1,0,0,0,0);
  check(11,2,0,0,0,0);
  check(11,8,0,0,0,0);
  check(11,9,0,0,0,0);
  for (k32 op=9;op<=11;++op) {
    check(op,0,0,0,0,0);
    check(op,N,0,0,0,0);
    check(op,BASE-1,0,0,0,0);
    check(op,P,0,0,0,0);
    check(op,UINT32_MAX,0,0,0,0);
    check(op,op==11 ? 7 : 5,1,0,0,0);
  }
  for (k32 op=0;op<32;++op)
    if (op<9 || op>11) check(op,7,0,0,0,0);
  printf("binary REFL, ASM, BETA passed %u tests\n",count);
  munmap(a,size);
}
