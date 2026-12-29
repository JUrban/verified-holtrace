/* Identical standard comparison vectors in the loader and the search. */
#include "typed-goals.h"
#define VECTOR(x) {x,sizeof(x)/sizeof(*x)}
const struct vector ht_standard[3]={VECTOR(ht_eta),VECTOR(ht_select),VECTOR(ht_infinity)};
#undef VECTOR
