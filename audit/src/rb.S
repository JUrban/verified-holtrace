/* Literal REFL and BETA. R11 holds the rule operand. */
#include "claims.h"
.text
.global ht_rb
.type ht_rb,@function
ht_rb:
    cmpq $82,HT_WAIT(%rdi)
    je .Lclaim
    cmpq $66,HT_WAIT(%rdi)
    jne .Lmore
.Lclaim:
    mov HT_ENDS(%rdi),%rdx
    mov HT_NTHMS(%rdi),%rcx
    mov (%rdx,%rcx,8),%r8
    lea 1(%r8),%rax
    cmp %rax,8(%rdx,%rcx,8)
    jne .Lno
    mov HT_CELLS(%rdi),%r9
    mov HT_TMS(%rdi),%rdx
    mov HT_LEFT(%rdi),%rcx
    mov (%rdx,%rcx,8),%r11
    shr $32,%r11
    mov (%r9,%r8,8),%rcx
    mov (%rdx,%rcx,8),%rax
    mov HT_TERMS(%rdi),%rdx
    .incbin "build/rawequation.bin"
    cmp %r11,%r8
    jne .Lno
    cmpq $82,HT_WAIT(%rdi)
    jne .Lbeta
    cmp %r8,%r9
    jne .Lno
    jmp .Lyes
.Lbeta:
    /* The redex must be an application. Compare the entire abstraction
       key using its argument as binder and the claim RHS as body. */
    mov %r8,%rax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%r8d
    and $0x7fffffff,%r8d
    shr $31,%rax
    and $0x7fffffff,%eax
    dec %rax
    shl $4,%rax
    mov $3,%r10d
    shl $31,%r10
    add %r8,%r10
    shl $31,%r10
    add %r9,%r10
    cmp %r10,(%rdx,%rax)
    jne .Lno
.Lyes:
    mov $1,%eax
    ret
.Lno:
    xor %eax,%eax
    ret
.Lmore:
.size ht_rb, .-ht_rb
.section .note.GNU-stack,"",@progbits
