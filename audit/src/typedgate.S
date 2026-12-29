/* Extended record dispatch immediately after the classical gate.
   The original drive still handles EOF, postcondition checks, and
   the transition to the next record. */
#include "typed.h"
.text
.global ht_typedgate
.type ht_typedgate,@function
ht_typedgate:
.Lgate:
.set .Lold, .Lgate-3578
    cmp $98,%rdx
    je .Ltype
    cmp $99,%rdx
    je .Lconstant
    cmp $116,%rdx
    je .Lclaim
    cmp $97,%rdx
    jae .Lprevious
    cmp $47,%rdx
    je .Lprevious
#ifdef HT_INTRO
    /* A pruner can omit any unused declaration theorem. Keep the
       layout of the shared gate and jump straight to dispatch. */
    jmp .Ldispatch
    .fill 8,1,0x90
.Ldispatch:
#else
    /* Replacing a pending C is allowed. A and D require their t. */
    cmpq $1,HT_FRESH(%rbx)
    ja .Lbad
#endif
    cmp $65,%rdx
    je .Lintro
    cmp $68,%rdx
    je .Lcompanion
.Lprevious:
    jmp .Lold
.Lbad:
    xor %eax,%eax
    ret
.Lcompanion:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lbad
    mov %rdx,HT_LAST_TAG(%rbx)
    jmp .Ldread
.Lclaim:
    cmpq $1,HT_FRESH(%rbx)
    jbe .Lprevious
    mov %rdx,HT_LAST_TAG(%rbx)
    jmp .Ltheorem
.Ltype:
    mov %rdx,HT_LAST_TAG(%rbx)
    push %r12
    push %r13
    sub $144,%rsp
    mov %rsp,%r12
    mov $16,%r15d
    call .Lbfull
    add $144,%rsp
    pop %r13
    pop %r12
    ret
.Lintro:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lbad
    mov %rdx,HT_LAST_TAG(%rbx)
    push %r12
    push %r13
    sub $384,%rsp
    mov %rsp,%r13
    lea 256(%rsp),%r15
    mov $16,%ecx
    call .Lainstall
    add $384,%rsp
    pop %r13
    pop %r12
    ret

/* A subset name is absent from the C equation table. Match it against
   the companion schemes before using the shared qualified publisher. */
.Lconstant:
    cmpq $1,HT_NOPS(%rbx)
    je .Lprevious
    mov %rdx,HT_LAST_TAG(%rbx)
    mov %rdi,%r14
    mov %rsi,%r15
    mov HT_NTYS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lold+1022
    cmp $-1,%rdx
    je .Lbad
    mov %r14,%rdi
    mov %r15,%rsi
    cmp $1,%rdx
    jne .Lfind
    movzbq -1(%rdi,%rsi),%rcx
    cmp $61,%rcx
    je .Lold+188
    cmp $64,%rcx
    je .Lold+188
.Lfind:
    mov HT_TYS(%rbx),%rcx
    mov (%rcx,%rax,8),%r8
    push %rdi
    push %rsi
    add %rsi,%rdi
    sub %rdx,%rdi
    mov %rdx,%rsi
    call .Luse
    pop %rsi
    pop %rdi
    test %rax,%rax
    je .Lold+198
    mov $99,%r14d
    jmp .Lold+1328
.Luse:
    .incbin "build/bijuse.bin"
.Lbfull:
    .incbin "build/bfull.bin"
.Lainstall:
    .incbin "build/ainstall.bin"
.Ldread:
    .incbin "build/dread.bin"
.Ltheorem:
    .incbin "build/bijtheorem.bin"
.size ht_typedgate,.-ht_typedgate
.section .note.GNU-stack,"",@progbits
