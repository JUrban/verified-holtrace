/* A substitution record survives further declarations and the staging
   of a claim. Its private storage must not overlap those two headers. */
#include "claims.h"
#include "project.h"
#define HT_IDS      288
#define HT_ID_CAP   296
#define HT_NIDS     304
#define HT_SUB_SIZE 312
#ifndef __ASSEMBLER__
struct ht_inst {
    struct ht_claims core;
    struct ht_projection projection;
    uint64_t *ids;
    uint64_t capacity, used;
};
_Static_assert(offsetof(struct ht_inst,projection)==HT_CLAIMS_SIZE,"projection");
_Static_assert(offsetof(struct ht_inst,ids)==HT_IDS,"ids");
_Static_assert(offsetof(struct ht_inst,capacity)==HT_ID_CAP,"capacity");
_Static_assert(offsetof(struct ht_inst,used)==HT_NIDS,"count");
_Static_assert(sizeof(struct ht_inst)==HT_SUB_SIZE,"layout");
#endif
