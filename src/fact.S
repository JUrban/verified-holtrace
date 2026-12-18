#include "opaque.h"
.text
.global ht_fact
.type ht_fact,@function
ht_fact:
#include "fact.inc"
.size ht_fact,.-ht_fact
.section .note.GNU-stack,"",@progbits
