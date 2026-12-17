/* Pair storage is addressed in words. The count is even at every claim. */
#include "rules.h"
#define HT_IDS      184
#define HT_ID_CAP   192
#define HT_NIDS     200
#define HT_SUB_SIZE 208

#ifndef __ASSEMBLER__
struct ht_subs {
    struct ht_rules rules;
    uint64_t *ids;
    uint64_t capacity, used;
};
_Static_assert(offsetof(struct ht_subs,ids)==HT_IDS,"ids");
_Static_assert(offsetof(struct ht_subs,capacity)==HT_ID_CAP,"capacity");
_Static_assert(offsetof(struct ht_subs,used)==HT_NIDS,"used");
_Static_assert(sizeof(struct ht_subs)==HT_SUB_SIZE,"layout");
#endif
