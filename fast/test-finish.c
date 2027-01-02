/* Boundary writes into both 32-bit-word arenas, handle reuse, and
   the lifetime check at every position in a small set. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
typedef uint32_t k32;
typedef uint64_t k64;
typedef struct { k32 a,b; k64 bl; } knode;
extern k64 ht_bin_finish(const knode *, k32 *, const k32 *, k64, k64, k64);
enum { HB=1u<<22, END=1u<<30, CAP=65536 };
static knode nodes[HB+CAP];
static k32 *arena, w[CAP];
static unsigned calls;
static void check(k32 n, k32 ar, k32 h, k32 cache, int temp) {
  k64 bits=0;
  k32 next=h+n+3, limit=ar ? END : HB;
  for (k32 i=0; i<n; ++i) {
    w[i]=((int)i==temp) ? i+1 : HB+i;
    bits |= (nodes[w[i]].bl=(k64)1<<((7*i)%64));
  }
  k64 expect=(k64)h<<32;
  int copy=0;
  if (n==1) {
    if (ar && temp==0) expect=0;
    else expect |= 0x80000000u | w[0];
  } else if (n) {
    if (cache && (!ar || cache>=HB)) expect |= cache;
    else if (next>limit || (ar && temp>=0)) expect=0;
    else { copy=1; expect=((k64)next<<32)|h; }
  }
  const k32 marker=0xdeadc0de;
  arena[h-1]=marker;
  if (h<limit) arena[h]=marker;
  if (next<END) arena[next]=marker;
  if (limit<END) arena[limit]=marker;
  k64 out=ht_bin_finish(nodes,arena,w,n,h,((k64)ar<<32)|cache);
  ++calls;
  assert(out==expect && arena[h-1]==marker);
  if (copy) {
    k64 bl;
    memcpy(&bl,arena+h+1,8);
    assert(arena[h]==n && bl==bits && !memcmp(arena+h+3,w,n*4));
  } else if (h<limit && (out || next>limit)) assert(arena[h]==marker);
  if (next<END) assert(arena[next]==marker);
  if (limit<END) assert(arena[limit]==marker);
}
int main(void) {
  arena=mmap(NULL,4ull*END,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  assert(arena!=MAP_FAILED);
  for (k32 ar=0; ar<2; ++ar) {
    k32 lo=ar ? HB : 2, hi=ar ? END : HB;
    for (k32 n=0; n<=32; ++n) {
      for (int temp=-1; temp<(int)n; ++temp) {
        check(n,ar,lo,0,temp);
        check(n,ar,hi-n-3,0,temp);
        check(n,ar,hi-n-2,0,temp);
        check(n,ar,hi,0,temp);
        if (n>=2) {
          check(n,ar,lo+256,2,temp);
          if (temp<0) check(n,ar,hi,HB,-1);
        }
      }
    }
    check(CAP,ar,hi-CAP-3,0,-1);
    check(CAP,ar,hi-CAP-2,0,-1);
  }
  printf("binary hypothesis storage passed %u cases\n",calls);
}
