/* Internal layout for the native fast path. VM is indexed by node ID.
 * Only pages for actual variables need to be touched. */
#include <stddef.h>
typedef struct {
  k64 active, values, binders;
  k32 stamp, nvalues, nbinders, pad[7];
  k32 passed[1 << 14], bound[1 << 16];
  kval slots[MAXI];
} kmatch;
_Static_assert(offsetof(kmatch, active) == 0 && offsetof(kmatch, values) == 8 &&
               offsetof(kmatch, binders) == 16 && offsetof(kmatch, stamp) == 24 &&
               offsetof(kmatch, nvalues) == 28 && offsetof(kmatch, nbinders) == 32 &&
               offsetof(kmatch, passed) == 64 && offsetof(kmatch, bound) == 65600 &&
               offsetof(kmatch, slots) == 327744 && sizeof(kval) == 8 &&
               offsetof(kval, m) == 4, "match.S layout");
extern k64 ht_bin_match(const knode *, const k32 *, kmatch *, k64, k64, void *);
extern k64 ht_bin_capture(const knode *, const kmatch *, void *);
extern k64 ht_bin_begin(kmatch *, k64);
extern k64 ht_bin_pair(const knode *, const k32 *, kmatch *, k64, k64, k64);
