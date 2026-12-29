/* Mutable inference state follows the declaration header. */
#include "layout.h"
#define HT_WAIT    152
#define HT_LEFT    160
#define HT_RIGHT   168
#define HT_NTHMS   176
#define HT_FIXED_SIZE 184

#ifndef __ASSEMBLER__
struct ht_rules {
    struct ht_declarations decl;
    uint64_t pending, left, right, nthms;
};
_Static_assert(offsetof(struct ht_rules,pending)==HT_WAIT,"pending");
_Static_assert(offsetof(struct ht_rules,left)==HT_LEFT,"left");
_Static_assert(offsetof(struct ht_rules,right)==HT_RIGHT,"right");
_Static_assert(offsetof(struct ht_rules,nthms)==HT_NTHMS,"nthms");
_Static_assert(sizeof(struct ht_rules)==HT_FIXED_SIZE,"layout");
#endif
