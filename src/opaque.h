#include "exports.h"
#define HT_GOAL         352
#define HT_GOAL_WORDS   360
#define HT_SYMBOLS      368
#define HT_NEXT_PIN     376
#define HT_REMAINING    384
#define HT_FRESH        392
#define HT_LAST_TAG     400
#define HT_ETA          408
#define HT_SELECT       424
#define HT_INFINITY     440
#define HT_OPAQUE_SIZE  456
#ifndef __ASSEMBLER__
struct ht_pin {
    const uint8_t *name;
    uint64_t size;
    const uint16_t *intro;
    uint64_t intro_words;
    const uint16_t *claim;
    uint64_t claim_words;
};
_Static_assert(sizeof(struct ht_pin)==48,"declaration pin");
_Static_assert(offsetof(struct ht_pin,intro)==16,"intro pin");
_Static_assert(offsetof(struct ht_pin,claim)==32,"claim pin");
#endif
