/* U t followed by the two-slot claim t |- t. Compare canonical typed
   references, allowing repeated declarations of the same term. This
   fast path is deliberately restricted to literal representatives. */
#include "claims.h"
.text
.global ht_assume
.type ht_assume,@function
ht_assume:
    cmpq $85,HT_WAIT(%rdi)
    jne .Lmore
    mov HT_ENDS(%rdi),%rdx
    mov HT_NTHMS(%rdi),%rcx
    mov (%rdx,%rcx,8),%r8
    lea 2(%r8),%rax
    cmp %rax,8(%rdx,%rcx,8)
    jne .Lno
    mov HT_CELLS(%rdi),%r9
    mov HT_TMS(%rdi),%rdx
    mov HT_LEFT(%rdi),%rcx
    mov (%rdx,%rcx,8),%rax
    mov (%r9,%r8,8),%rcx
    cmp %rax,(%rdx,%rcx,8)
    jne .Lno
    mov 8(%r9,%r8,8),%rcx
    cmp %rax,(%rdx,%rcx,8)
    jne .Lno
    mov HT_TYPES(%rdi),%rdx
    mov %eax,%eax
    dec %rax
    shl $4,%rax
    cmpq $0,(%rdx,%rax)
    jne .Lno
    mov $1,%eax
    ret
.Lno:
    xor %eax,%eax
    ret
.Lmore:
.size ht_assume, .-ht_assume
.section .note.GNU-stack,"",@progbits
