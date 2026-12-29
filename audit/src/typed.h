/* Extended declaration context. The first 456 bytes match opaque.h. */
#include "opaque.h"
#define HT_OPS           456
#define HT_NOPS          464
#define HT_TYPE_MARKER   472
#define HT_TYPED_SIZE    480
#define HT_BIJECTIONS    480
#define HT_OP_LIMIT      488
#define HT_INSTALL_SIZE  496
#define HT_ANCHOR        496
#define HT_REQUIRED      504
#define HT_PINNED_SIZE   512

#ifndef __ASSEMBLER__
struct ht_operator {
    const uint8_t *name;
    uint64_t size, arity, stamp;
};
struct ht_bijection {
    const uint8_t *abs_name;
    uint64_t abs_size, predicate_slot, abs_scheme;
    const uint8_t *rep_name;
    uint64_t rep_size, abstract_type, rep_scheme;
};
_Static_assert(sizeof(struct ht_bijection)==64,"bijection row");
_Static_assert(sizeof(struct ht_operator)==32,"type operator row");
_Static_assert(HT_OPS == HT_OPAQUE_SIZE,"extended context");
#endif
