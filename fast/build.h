/* Mutable cursors shared with the instruction loop. Hints are packed
 * in 64-bit words. The depth is live only between request and resume. */
typedef struct {
  k32 next[2];
  const k32 *ref, *rend;
  const k64 *hint, *hend;
  k64 bits;
  k32 left, depth;
} kbuilder;
_Static_assert(offsetof(kbuilder, next)==0 && offsetof(kbuilder, ref)==8 &&
               offsetof(kbuilder, rend)==16 && offsetof(kbuilder, hint)==24 &&
               offsetof(kbuilder, hend)==32 && offsetof(kbuilder, bits)==40 &&
               offsetof(kbuilder, left)==48 && offsetof(kbuilder, depth)==52, "build.S layout");
extern k64 ht_bin_build(knode *, k32 *, kmatch *, k64, kbuilder *, void *);
