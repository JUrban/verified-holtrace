/* Check the conclusion of A (RCX=0) or D (RCX=1) for the subset
   at R14. RAX is the packed claim slot and RBX the context. */
#include "typed.h"
.text
.global ht_bijclaim
.type ht_bijclaim,@function
ht_bijclaim:
    mov HT_TERMS(%rbx),%rdx
    test %rcx,%rcx
    jne .Lrep
    lea 32(%r14),%r15
    lea .La(%rip),%r11
    jmp .Llaw
.Lrep:
    .incbin "build/rawequation.bin"
    /* Left side must be the saved predicate applied to exactly
       the argument used by the inner equality on the right. */
    dec %r8
    shl $4,%r8
    mov (%rdx,%r8),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lbad
    mov %eax,%ecx
    and $0x7fffffff,%ecx
    je .Lbad
    shr $31,%rax
    and $0x7fffffff,%eax
    mov 16(%r14),%rdi
    mov HT_TMS(%rbx),%rsi
    mov (%rsi,%rdi,8),%rsi
    shr $32,%rsi
    cmp %rsi,%rax
    jne .Lbad
    mov %r9,%rax
    shl $32,%rax
    mov %r14,%r15
    add $32,%r14
    lea .Lr(%rip),%r11
    jmp .Llaw
.Lbad:
    xor %eax,%eax
    ret
.La:
    .byte 97
.Lr:
    .byte 114
.Llaw:
    .incbin "build/bijlaw.bin"
.size ht_bijclaim,.-ht_bijclaim
.section .note.GNU-stack,"",@progbits
