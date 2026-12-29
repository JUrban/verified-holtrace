/* Declaration comparison for the two-file engine. The context
   and code offsets of the shared routines stay unchanged. */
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

/* Watch C at installation and t only for a pending D. */
    cmpq $0,HT_REQUIRED(%rbx)
    je .Lpass
    cmp $67,%rdx
    je .Lwatch
    cmp $116,%rdx
    jne .Lpass
    cmpq $2,HT_FRESH(%rbx)
    ja .Lwatch
.Lpass:
    jmp .Ltyped
.Lwatch:
    call .Ltyped
    test %eax,%eax
    je .Lexit
    cmpq $1,HT_FRESH(%rbx)
    jne .Larchive
    /* C leaves the installed one-based slot in R14. */
    lea -1(%r14),%rax
    jmp .Lcompare
.Larchive:
    mov HT_NTHMS(%rbx),%rcx
    mov HT_ENDS(%rbx),%rax
    mov (%rax,%rcx,8),%rax
    mov HT_CELLS(%rbx),%rcx
    mov -8(%rcx,%rax,8),%rax
.Lcompare:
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
