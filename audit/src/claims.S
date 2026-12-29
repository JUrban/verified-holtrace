/* Place after ht_fixed. The only remaining calls are t and EOF.
   The validator following this module takes (context, is_claim).
   Claims are visible to later instructions only after a positive result. */
#include "claims.h"
.text
.global ht_claims
.type ht_claims,@function
ht_claims:
    test %rdx,%rdx
    je .Leof
    cmp $116,%rdx
    jne .Lreject
    cmpq $0,HT_WAIT(%rbx)
    je .Lreject
    mov HT_NTHMS(%rbx),%rax
    cmp HT_LIMIT(%rbx),%rax
    jae .Lreject
    mov HT_ENDS(%rbx),%rdx
    mov (%rdx,%rax,8),%rax
    mov HT_ROOM(%rbx),%r9
    sub %rax,%r9
    jbe .Lreject
    mov HT_CELLS(%rbx),%r8
    lea (%r8,%rax,8),%r8
    mov HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    push %rax
    call .Lsequence
    pop %rcx
    cmp $-1,%rax
    je .Lreject
    test %rax,%rax
    je .Lreject
    add %rcx,%rax
    mov HT_NTHMS(%rbx),%rcx
    mov HT_ENDS(%rbx),%rdx
    mov %rax,8(%rdx,%rcx,8)
    mov %rbx,%rdi
    mov $1,%esi
    push %rcx
    call .Lvalidator
    pop %rcx
    test %rax,%rax
    je .Lreject
    inc %rcx
    mov %rcx,HT_NTHMS(%rbx)
    movq $0,HT_WAIT(%rbx)
    mov $1,%eax
    ret
.Leof:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lreject
    cmpq $0,HT_NTHMS(%rbx)
    je .Lreject
    mov %rbx,%rdi
    xor %esi,%esi
    jmp .Lvalidator
.Lreject:
    xor %eax,%eax
    ret
.Lsequence:
    .incbin "build/rawsequence.bin"
.Lvalidator:
.size ht_claims, .-ht_claims
.section .note.GNU-stack,"",@progbits
