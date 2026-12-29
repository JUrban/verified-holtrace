/* Offsets in the context passed to the single-core driver. */
#define HT_NAMES       0
#define HT_NN          8
#define HT_NAME_CAP   16
#define HT_NAME_HEADS 24
#define HT_TYPES      32
#define HT_NT         40
#define HT_TYPE_CAP   48
#define HT_TYPE_HEADS 56
#define HT_TERMS      64
#define HT_NM         72
#define HT_TERM_CAP   80
#define HT_TERM_HEADS 88
#define HT_TYS        96
#define HT_NTYS      104
#define HT_TY_LIMIT  112
#define HT_TMS       120
#define HT_NTMS      128
#define HT_TM_LIMIT  136
#define HT_CLASSES   144
#define HT_DECL_SIZE 152

#ifndef __ASSEMBLER__
#include <stddef.h>
#include <stdint.h>
struct ht_record { uint64_t key, prev; };
struct ht_pool {
    struct ht_record *records;
    uint64_t used, capacity, *heads;
};
struct ht_slots { uint64_t *words, used, capacity; };
struct ht_declarations {
    struct ht_pool names, types, terms;
    struct ht_slots tys, tms;
    const unsigned char *classes;
};
#define HT_OFFSET(field, offset) \
    _Static_assert(offsetof(struct ht_declarations,field)==offset,#field)
HT_OFFSET(names.records,HT_NAMES);
HT_OFFSET(names.used,HT_NN);
HT_OFFSET(names.capacity,HT_NAME_CAP);
HT_OFFSET(names.heads,HT_NAME_HEADS);
HT_OFFSET(types.records,HT_TYPES);
HT_OFFSET(types.used,HT_NT);
HT_OFFSET(types.capacity,HT_TYPE_CAP);
HT_OFFSET(types.heads,HT_TYPE_HEADS);
HT_OFFSET(terms.records,HT_TERMS);
HT_OFFSET(terms.used,HT_NM);
HT_OFFSET(terms.capacity,HT_TERM_CAP);
HT_OFFSET(terms.heads,HT_TERM_HEADS);
HT_OFFSET(tys.words,HT_TYS);
HT_OFFSET(tys.used,HT_NTYS);
HT_OFFSET(tys.capacity,HT_TY_LIMIT);
HT_OFFSET(tms.words,HT_TMS);
HT_OFFSET(tms.used,HT_NTMS);
HT_OFFSET(tms.capacity,HT_TM_LIMIT);
HT_OFFSET(classes,HT_CLASSES);
_Static_assert(sizeof(struct ht_declarations)==HT_DECL_SIZE,"layout");
#undef HT_OFFSET
#endif
