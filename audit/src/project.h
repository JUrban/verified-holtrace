/* One-based IDs. Slot zero is unused in both auxiliary arrays. */
#ifndef HT_DECL_SIZE
#include "layout.h"
#endif
#define LP_RECORDS 0
#define LP_USED    8
#define LP_CAP    16
#define LP_HEADS  24
#define LP_MASKS  32
#define LP_CACHE  40
#define LP_FILLED 48
#define LP_NAMED  56
#define LP_FUEL   64
#define LP_FRAMES 65536
#ifndef __ASSEMBLER__
struct ht_projection {
    struct ht_pool pool;
    uint32_t *masks, *cache;
    uint64_t filled;
    const struct ht_record *named;
    uint64_t fuel;
};
_Static_assert(offsetof(struct ht_projection,masks)==LP_MASKS,"masks");
_Static_assert(offsetof(struct ht_projection,cache)==LP_CACHE,"cache");
_Static_assert(offsetof(struct ht_projection,filled)==LP_FILLED,"filled");
_Static_assert(offsetof(struct ht_projection,named)==LP_NAMED,"named");
_Static_assert(offsetof(struct ht_projection,fuel)==LP_FUEL,"fuel");
extern uint64_t ht_project(struct ht_projection *,uint64_t);
extern uint64_t ht_alpha(struct ht_projection *,uint64_t,uint64_t);
#endif
