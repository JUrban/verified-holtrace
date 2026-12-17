/* A theorem is a nonempty interval of absolute term slots. Its last slot
   is the conclusion. ends[0] = 0 and ends[i+1] is the exclusive end of i.
   The next interval is private until the validator succeeds. */
#include "rules.h"
#define HT_CELLS   184
#define HT_ROOM    192
#define HT_ENDS    200
#define HT_LIMIT   208
#define HT_CLAIMS_SIZE 216
#ifndef __ASSEMBLER__
struct ht_claims {
    struct ht_rules rules;
    uint64_t *cells, room, *ends, limit;
};
_Static_assert(offsetof(struct ht_claims,cells)==HT_CELLS,"cells");
_Static_assert(offsetof(struct ht_claims,room)==HT_ROOM,"room");
_Static_assert(offsetof(struct ht_claims,ends)==HT_ENDS,"ends");
_Static_assert(offsetof(struct ht_claims,limit)==HT_LIMIT,"limit");
_Static_assert(sizeof(struct ht_claims)==HT_CLAIMS_SIZE,"layout");
#endif
