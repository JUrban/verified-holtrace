/* t payload with pending A or D. Exactly one term, no hypotheses. */
#include "typed.h"
.text
.global ht_bijtheorem
.type ht_bijtheorem,@function
ht_bijtheorem:
    mov HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    test %rdx,%rdx
    je .Lpublish
    xor %eax,%eax
    ret
.Lslot:
    .incbin "build/slotcode.bin"
.Lpublish:
    .incbin "build/bijpublish.bin"
.size ht_bijtheorem,.-ht_bijtheorem
.section .note.GNU-stack,"",@progbits
