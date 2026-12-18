/* Export labels have their own namespace. A zero entry means that the
   corresponding suffix ID has not yet been used as a theorem name. */
#include "inst.h"
#define HT_LABELS 312
#define HT_LABEL_COUNT 320
#define HT_LABEL_CAP 328
#define HT_LABEL_HEADS 336
#define HT_EXPORTS 344
#define HT_EXPORT_SIZE 352
#ifndef __ASSEMBLER__
struct ht_exports {
    struct ht_inst checker;
    struct ht_pool labels;
    uint64_t *exports;
};
_Static_assert(offsetof(struct ht_exports,labels)==HT_LABELS,"label pool");
_Static_assert(offsetof(struct ht_exports,labels.used)==HT_LABEL_COUNT,"suffix count");
_Static_assert(offsetof(struct ht_exports,labels.capacity)==HT_LABEL_CAP,"suffix capacity");
_Static_assert(offsetof(struct ht_exports,labels.heads)==HT_LABEL_HEADS,"suffix buckets");
_Static_assert(offsetof(struct ht_exports,exports)==HT_EXPORTS,"theorem slots");
_Static_assert(sizeof(struct ht_exports)==HT_EXPORT_SIZE,"export layout");
#endif
