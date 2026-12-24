/* RBX context, RBP predicate slot, RAX parameter type ID.
   The high half of the packed term slot is the node ID. */
#include "layout.h"
.text
.global ht_apcheck
.type ht_apcheck,@function
ht_apcheck:
    mov %rax,%rcx
    mov HT_TMS(%rbx),%r8
    mov (%r8,%rbp,8),%r8
    shr $32,%r8
    mov HT_TYPES(%rbx),%rdi
    mov HT_TERMS(%rbx),%rsi
    mov HT_NAMES(%rbx),%rdx
    .incbin "build/acover.bin"
.size ht_apcheck,.-ht_apcheck
.section .note.GNU-stack,"",@progbits
