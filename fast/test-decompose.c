/* Deliberately put invalid child numbers behind non-application tags. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
typedef uint32_t k32;
typedef uint64_t k64;
typedef struct { k32 a, b; k64 bl; } knode;
extern k64 ht_bin_decompose(const knode *, k64);
int main(void) {
  knode nodes[7] = {0};
  unsigned n = 0;
  for (k32 a=0; a<8; ++a) for (k32 b=0; b<8; ++b)
  for (k32 c=0; c<8; ++c) for (k32 d=0; d<4; ++d) {
    nodes[6] = (knode){(a<<29) | (a==3 ? 5 : 0x7ffffff), 4, 0};
    nodes[5] = (knode){(b<<29) | (b==3 ? 1 : 0x7ffffff), 3, 0};
    nodes[1] = (knode){(c<<29) | d, 0, 0};
    k64 expect = (a==3 && b==3 && c==2 && d==1) ? (UINT64_C(4)<<32 | 3) : 6;
    assert(ht_bin_decompose(nodes, 6) == expect);
    ++n;
  }
  printf("binary equation decomposition passed %u tag and name cases\n", n);
}
