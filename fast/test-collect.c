/* Differential order tests and capacity cases for hypothesis union. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef uint32_t k32;
typedef uint64_t k64;
extern k64 ht_bin_collect(k32 *, k64, const k32 *, k64, k64);
enum { CAP=65536 };
static k32 a[CAP+1], b[CAP+1];
static k32 add(k32 n, k32 t) {
  for (k32 i=0; i<n; ++i) if (b[i] == t) return n;
  b[n] = t;
  return n+1;
}
int main(void) {
  unsigned n = 0;
  for (unsigned w=0; w<65536; ++w) {
    k32 xs[8], m=0;
    for (unsigned i=0; i<8; ++i) xs[i] = 1u << (9*((w>>(2*i))&3));
    for (unsigned i=0; i<4; ++i) {
      k64 r = ht_bin_collect(a, m, NULL, 0, xs[i]);
      m = add(m,xs[i]);
      assert(r == m && !memcmp(a,b,4*m));
    }
    k64 r = ht_bin_collect(a, m, xs+4, 4, 0);
    for (unsigned i=4; i<8; ++i) m = add(m,xs[i]);
    assert(r == m && !memcmp(a,b,4*m));
    ++n;
  }
  for (k32 i=0; i<CAP; ++i) a[i]=i+1;
  a[CAP]=0x12345678;
  assert(ht_bin_collect(a,CAP,NULL,0,CAP)==CAP);
  assert(ht_bin_collect(a,CAP,NULL,0,1)==CAP);
  assert(ht_bin_collect(a,CAP,NULL,0,CAP+1)==0);
  assert(ht_bin_collect(a,CAP-1,NULL,0,CAP)==CAP);
  k32 extra[]={CAP+1, CAP+2};
  assert(ht_bin_collect(a,CAP-1,extra,2,0)==0);
  assert(a[CAP-1]==CAP+1 && a[CAP]==0x12345678);
  printf("binary hypothesis union passed %u order cases and full-list tests\n",n);
}
