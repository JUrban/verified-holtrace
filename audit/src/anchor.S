/* A required formula counts only when the ordinary checker has
   successfully published the exact C or D declaration fact. The
   cursor is independent of the untrusted name manifest. */
#include "typed.h"
.text
.global ht_anchor
.type ht_anchor,@function
ht_anchor:
.Lhere:
.set .Ltyped, .Lhere-6957
.set .Lold, .Ltyped-3578
    cmpq $0,HT_REQUIRED(%rbx)
    je .Lold
    xor %eax,%eax
    ret

/* Record entry at byte 17. */
    cmp $116,%rdx
    jne .Ltyped
    cmpq $0,HT_REQUIRED(%rbx)
    je .Ltyped
    cmpq $0,HT_FRESH(%rbx)
    je .Ltyped
    cmpq $2,HT_FRESH(%rbx)
    je .Ltyped
    call .Ltyped
    test %rax,%rax
    je .Lexit
    mov HT_NTHMS(%rbx),%rcx
    mov HT_ENDS(%rbx),%rax
    mov (%rax,%rcx,8),%rax
    mov HT_CELLS(%rbx),%rcx
    mov -8(%rcx,%rax,8),%rax
    mov HT_ANCHOR(%rbx),%rsi
    call .Lold+740
    test %rax,%rax
    je .Lskip
    addq $16,HT_ANCHOR(%rbx)
    decq HT_REQUIRED(%rbx)
.Lskip:
    mov $1,%eax
.Lexit:
    ret
.size ht_anchor,.-ht_anchor
.section .note.GNU-stack,"",@progbits
