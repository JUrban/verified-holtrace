/* RBX context, R13 first parameter row, R12 count, RBP output.
   Fill the vector consumed by ht_tychain, in descriptor order.
   No allocation. The caller supplies one word per parameter. */
#include "layout.h"
.text
.global ht_tvargs
.type ht_tvargs,@function
ht_tvargs:
    mov %r13,%r14
    xor %r15d,%r15d
.Lmore:
    cmp %r12,%r15
    je .Lok
    mov HT_NAMES(%rbx),%rdi
    mov HT_TYPES(%rbx),%rsi
    mov HT_NT(%rbx),%rdx
    mov (%r14),%rcx
    mov 8(%r14),%r8
    call .Lfind
    test %rax,%rax
    je .Ldone
    mov %rax,(%rbp,%r15,8)
    inc %r15
    add $16,%r14
    jmp .Lmore
.Lok:
    mov %r12,%r11
    xor %ecx,%ecx
    mov $1,%eax
.Ldone:
    ret
.Lfind:
    .incbin "build/tvfind.bin"
.size ht_tvargs,.-ht_tvargs
.section .note.GNU-stack,"",@progbits
