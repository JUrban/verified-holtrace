/* Before projection, check the abstraction variable and locate the
   parent hypotheses. Continue with projection for every other tag. */
#include "claims.h"
.text
.global ht_absopen
.type ht_absopen,@function
ht_absopen:
    cmpq $70,HT_WAIT(%rdi)
    jne .Lskip
    mov HT_TMS(%rdi),%r10
    mov HT_LEFT(%rdi),%r11
    mov (%r10,%r11,8),%r11
    shr $32,%r11
    mov HT_TERMS(%rdi),%rdx
    mov %r11,%rax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    shr $62,%rax
    jnz .Lno
    mov HT_ENDS(%rdi),%rax
    mov HT_RIGHT(%rdi),%r8
    mov HT_CELLS(%rdi),%r9
    mov (%rax,%r8,8),%rsi
    mov 8(%rax,%r8,8),%rcx
    lea (%r9,%rsi,8),%rsi
    lea -8(%r9,%rcx,8),%rcx
    jmp .Lvisit
.Lno:
    xor %eax,%eax
    ret
.Lvisit:
.set .Lskip, .Lvisit + 140
.size ht_absopen, .-ht_absopen
.section .note.GNU-stack,"",@progbits
