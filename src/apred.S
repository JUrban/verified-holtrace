/* After A operands: R14 is a type slot, RBP is a predicate slot.
   Check the predicate has exactly the indicated domain and Bool range. */
#include "layout.h"
.text
.global ht_apred
.type ht_apred,@function
ht_apred:
    mov HT_TYS(%rbx),%rdx
    mov (%rdx,%r14,8),%rdx
    mov HT_TMS(%rbx),%rsi
    mov (%rsi,%rbp,8),%rsi
    mov %esi,%esi
    mov HT_TYPES(%rbx),%rdi
    .incbin "build/predicatecode.bin"
.size ht_apred, .-ht_apred
.section .note.GNU-stack,"",@progbits
