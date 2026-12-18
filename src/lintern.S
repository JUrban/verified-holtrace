/* RDI pool, RSI projected key, RDX free-variable mask. The embedded
   interner preserves R11 and RSI. Only publish a mask on a miss. */
#include "project.h"
.text
.global ht_lintern
.type ht_lintern,@function
ht_lintern:
    push %rdi
    mov %rdx,%r11
    mov %rsi,%rcx
    mov LP_USED(%rdi),%rsi
    mov LP_CAP(%rdi),%rdx
    mov LP_HEADS(%rdi),%r8
    mov LP_RECORDS(%rdi),%rdi
    call .Lbind
    pop %rdi
    cmp %rsi,%rax
    jbe .Ldone
    mov %rax,LP_USED(%rdi)
    mov LP_MASKS(%rdi),%rdx
    mov %r11d,(%rdx,%rax,4)
.Ldone:
    ret
.Lbind:
    .incbin "build/bindcode.bin"
.size ht_lintern, .-ht_lintern
.section .note.GNU-stack,"",@progbits
