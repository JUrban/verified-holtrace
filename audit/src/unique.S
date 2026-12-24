/* RDI context, RSI current hypothesis, R9 exclusive end, R10 slots,
   R11 cache. Reject a non-Boolean hypothesis or a duplicate projection.
   Success continues at the next byte. */
#include "claims.h"
.text
.global ht_unique
.type ht_unique,@function
ht_unique:
    cmp %rsi,%r9
    je .Lok
    mov (%rsi),%rax
    mov (%r10,%rax,8),%rax
    mov %eax,%ecx
    dec %rcx
    shl $4,%rcx
    mov HT_TYPES(%rdi),%r8
    cmpq $0,(%r8,%rcx)
    jne .Lno
    shr $32,%rax
    mov (%r11,%rax,4),%eax
    add $8,%rsi
    mov %rsi,%rcx
.Lscan:
    cmp %rcx,%r9
    je ht_unique
    mov (%rcx),%r8
    mov 4(%r10,%r8,8),%r8d
    cmp (%r11,%r8,4),%eax
    je .Lno
    add $8,%rcx
    jmp .Lscan
.Lno:
    xor %eax,%eax
    ret
.Lok:
.size ht_unique, .-ht_unique
.section .note.GNU-stack,"",@progbits
