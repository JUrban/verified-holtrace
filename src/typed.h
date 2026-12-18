/* Extended declaration context. The first 456 bytes match opaque.h. */
#include "opaque.h"
#define HT_OPS           456
#define HT_NOPS          464
#define HT_TYPE_MARKER   472
#define HT_TYPED_SIZE    480

#ifndef __ASSEMBLER__
struct ht_operator {
    const uint8_t *name;
    uint64_t size, arity, stamp;
};
_Static_assert(sizeof(struct ht_operator)==32,"type operator row");
_Static_assert(HT_OPS == HT_OPAQUE_SIZE,"extended context");
#endif
