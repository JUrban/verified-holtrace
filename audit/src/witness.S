/* A requires an earlier closed sequent |- P w. RDI = context,
   RSI = checked absolute theorem slot, RDX = checked predicate slot.
   The caller resolves the three operands before forming the new type. */
#include "claims.h"
.text
.global ht_witness
.type ht_witness,@function
ht_witness:
    mov HT_ENDS(%rdi),%rcx
    mov (%rcx,%rsi,8),%r8
    lea 1(%r8),%rax
    cmp %rax,8(%rcx,%rsi,8)
    jne .Lno
    mov HT_CELLS(%rdi),%r9
    mov HT_TMS(%rdi),%rcx
    mov (%r9,%r8,8),%rax
    mov (%rcx,%rax,8),%rax
    mov (%rcx,%rdx,8),%rdx
    mov HT_TERMS(%rdi),%r9
    shr $32,%rax
    dec %rax
    shl $4,%rax
    mov (%r9,%rax),%rax
    mov %rax,%rcx
    shr $62,%rcx
    cmp $2,%rcx
    jne .Lno
    shr $31,%rax
    and $0x7fffffff,%eax
    shr $32,%rdx
    cmp %rdx,%rax
    jne .Lno
    mov $1,%eax
    ret
.Lno:
    xor %eax,%eax
    ret
.size ht_witness, .-ht_witness
.section .note.GNU-stack,"",@progbits
