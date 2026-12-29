/* After ht_ajoin, validate both constants and the type operator.
   RBX context, R13 decoded rows, R11 parameter type. Return the new
   operator index, or zero. R11 is live again on success. */
#include "typed.h"
.text
.global ht_anames
.type ht_anames,@function
ht_anames:
    mov %r11,%r8
    lea 16(%r13),%rsi
    mov HT_NEXT_PIN(%rbx),%rdx
    mov HT_REMAINING(%rbx),%rcx
    call .Lpins
    test %rax,%rax
    je .Lreject
    mov (%r13),%rdi
    mov 8(%r13),%rsi
    mov HT_OPS(%rbx),%rdx
    mov HT_NOPS(%rbx),%rcx
    call .Lfresh
    test %rax,%rax
    jne .Lindex
.Lreject:
    ret
.Lindex:
    mov %r8,%r11
    mov HT_NOPS(%rbx),%rdx
    .incbin "build/opindex.bin"
.Lpins:
    .incbin "build/apins.bin"
.Lfresh:
    .incbin "build/opfresh.bin"
.size ht_anames, .-ht_anames
.section .note.GNU-stack,"",@progbits
