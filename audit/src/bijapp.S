/* Peel one application headed by the constant in row RSI.
   RBX is the context and R8 the term ID. Return the argument
   ID in R8 and the actual type ID of the head in RCX. */
#include "typed.h"
.text
.global ht_bijapp
.type ht_bijapp,@function
ht_bijapp:
    mov HT_TERMS(%rbx),%rdx
    dec %r8
    shl $4,%r8
    mov (%rdx,%r8),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    je .Lapp
    xor %eax,%eax
    ret
.Lapp:
    mov %eax,%r9d
    and $0x7fffffff,%r9d
    shr $31,%rax
    mov %eax,%r8d
    and $0x7fffffff,%r8d
    mov HT_NAMES(%rbx),%rdi
    mov 8(%rsi),%rcx
    mov (%rsi),%rsi
    mov $99,%r11d
    .incbin "build/rawdefhead.bin"
.size ht_bijapp,.-ht_bijapp
.section .note.GNU-stack,"",@progbits
