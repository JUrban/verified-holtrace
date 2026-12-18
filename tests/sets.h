#include "../src/claims.h"
#include "../src/project.h"

struct set_context {
    struct ht_claims core;
    struct ht_projection projection;
};
_Static_assert(offsetof(struct set_context,projection)==HT_CLAIMS_SIZE,"projection");
extern uint64_t try_sets(struct set_context *);
