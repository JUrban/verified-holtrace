/* Compare every combination of capacity, age, right-side sentinel
   and hypothesis representation around the two lifetime cutoffs. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
typedef uint32_t k32;
typedef uint64_t k64;
typedef struct { k32 l, r, h, x; } kthm;
extern k64 ht_bin_publish(kthm *, k64, k64, k64, k64, k64);
enum { BASE = 1u << 22, CAP = 1u << 27 };
#define LEN(x) (sizeof(x)/sizeof(*(x)))
int main(void) {
  const size_t size = sizeof(kthm) * CAP;
  kthm *a = mmap(0, size, PROT_READ|PROT_WRITE, MAP_ANONYMOUS|MAP_PRIVATE, -1, 0);
  assert(a != MAP_FAILED);
  const k32 cursors[] = {0, 1, BASE-65, BASE-64, BASE-1, BASE, CAP-65, CAP-64, CAP-1};
  const k32 ids[] = {0, 1, BASE-1, BASE, CAP-1};
  const k32 sets[] = {0, 2, BASE-1, BASE, CAP, (1u<<30)-1, 0x80000001u,
                      0x80000000u+BASE-1, 0x80000000u+BASE, 0x80000000u+CAP-1};
  unsigned n = 0;
  for (unsigned z=0; z<LEN(cursors); ++z)
  for (unsigned i=1; i<LEN(ids); ++i)
  for (unsigned j=0; j<LEN(ids); ++j)
  for (unsigned k=0; k<LEN(sets); ++k) {
    k32 pos = cursors[z], ar = pos >= BASE, l = ids[i], r = ids[j], h = sets[k];
    k32 tagless = h & 0x7fffffffu;
    int ok = pos < (ar ? CAP : BASE)-64 && (!ar ||
      (l>=BASE && (!r || r>=BASE) && (!h || tagless>=BASE)));
    a[pos] = (kthm){~0u,~0u,~0u,~0u};
    assert(ht_bin_publish(a, pos, ar, l, r, h) == (k64)ok);
    if (ok) assert(a[pos].l == l && a[pos].r == r && a[pos].h == h);
    else assert(a[pos].l == ~0u && a[pos].r == ~0u && a[pos].h == ~0u);
    ++n;
  }
  printf("binary theorem publication passed %u age and capacity cases\n", n);
  munmap(a, size);
}
