/* Extension to the supplied-goal driver. The caller supplies an ordered
   list of checked declaration and theorem patterns and a separate goal.
   A symbol table entry is the one-based physical slot of a C equation.
   Re-read that slot before checking the type of each use. */
#include "opaque.h"
.text
.global ht_opaquegate
.type ht_opaquegate,@function
ht_opaquegate:
.Lgate:
    .byte 0xe9
    .long .Lrecord - . - 4
    .byte 0xe9
    .long .Lpost - . - 4
.Lrecord:
    test %rdx,%rdx
    je .Leof
    mov %rdx,HT_LAST_TAG(%rbx)
    cmp $100,%rdx
    je .Luser
    cmp $99,%rdx
    je .Lconstant
    cmp $67,%rdx
    je .Lintro
    cmp $116,%rdx
    je .Lclaim
    cmp $47,%rdx
    je .Linner
    /* All other successful records below 'a' start an inference. */
    cmp $97,%rdx
    jae .Linner
    jmp .Lupper
    .fill 6,1,0x90
.Linner:
    jmp .Lgate-15185+14603
.Leof:
    cmpq $0,HT_FRESH(%rbx)
    jne .Lbad
    cmpq $0,HT_REMAINING(%rbx)
    jne .Lbad
    jmp .Lgate-15185+229
.Luser:
    mov $118,%r14d
    jmp .Lqualified

/* Dispatch the two primitive names only when the entire suffix is
   one byte long. Other symbols may end in the same character. */
.Lconstant:
    mov %rdi,%r14
    mov %rsi,%r15
    mov HT_NTYS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    cmp $-1,%rdx
    je .Lbad
    mov %r14,%rdi
    mov %r15,%rsi
    cmp $1,%rdx
    jne .Ldefined
    movzbq -1(%rdi,%rsi),%rax
    cmp $61,%rax
    je .Lprimitive
    cmp $64,%rax
    jne .Ldefined
.Lprimitive:
    mov %rbx,%rcx
    mov $99,%edx
    jmp .Linner
.Ldefined:
    mov $99,%r14d
    call .Lqualified
    test %rax,%rax
    je .Lbad
    mov HT_NTMS(%rbx),%rax
    mov HT_TMS(%rbx),%rdx
    mov -8(%rdx,%rax,8),%rax
    shr $32,%rax
    call .Lsymbol
    mov %rax,%r14
    mov %rsi,%r15
    mov HT_SYMBOLS(%rbx),%rdx
    mov (%rdx,%rax,8),%rax
    test %rax,%rax
    je .Lbad
    mov HT_TMS(%rbx),%rdx
    mov -8(%rdx,%rax,8),%rax
    call .Llhs
    cmp %r14,%rax
    jne .Lbad
    mov %r15,%rdx
    mov HT_TYPES(%rbx),%rdi
    jmp .Lscheme

/* Decode the suffix ID and the declared scheme from (vNAME = rhs).
   Each equation here has already passed an exact named-term check. */
.Llhs:
    shr $32,%rax
    mov HT_TERMS(%rbx),%rdi
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    shr $31,%rax
    and $0x7fffffff,%eax
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    and $0x7fffffff,%eax
.Lsymbol:
    mov HT_TERMS(%rbx),%rdi
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    mov %eax,%esi
    and $0x7fffffff,%esi
    shr $31,%rax
    mov HT_NAMES(%rbx),%rdi
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    shr $8,%rax
    ret

.Lintro:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lbad
    cmpq $0,HT_REMAINING(%rbx)
    je .Lbad
    lea (%rdi,%rsi),%r14
    mov HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    cmp $-1,%rdx
    je .Lbad
    mov HT_NEXT_PIN(%rbx),%r15
    cmp 8(%r15),%rdx
    jne .Lbad
    mov (%r15),%rsi
    sub %rdx,%r14
.Lname:
    test %rdx,%rdx
    je .Lcheck
    dec %rdx
    movzbq (%rsi,%rdx),%rcx
    cmp %cl,(%r14,%rdx)
    je .Lname
    jmp .Lbad
.Lcheck:
    push %rax
    lea 16(%r15),%rsi
    call .Lgate+2497

    pop %r14
    test %rax,%rax
    je .Lbad
    mov HT_TMS(%rbx),%rdx
    mov (%rdx,%r14,8),%rax
    call .Llhs
    mov HT_SYMBOLS(%rbx),%rdx
    cmpq $0,(%rdx,%rax,8)
    jne .Lbad
    inc %r14
    mov %r14,(%rdx,%rax,8)
    addq $48,HT_NEXT_PIN(%rbx)
    decq HT_REMAINING(%rbx)
    movq $1,HT_FRESH(%rbx)
    mov $1,%eax
    ret

.Lclaim:
    cmpq $0,HT_FRESH(%rbx)
    je .Linner
    mov HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    test %rdx,%rdx
    jne .Lbad
    push %rax
    mov HT_NEXT_PIN(%rbx),%rsi
    sub $16,%rsi
    call .Lgate+2499

    pop %r14
    test %rax,%rax
    je .Lbad
.Lpublish:
    mov HT_NTHMS(%rbx),%rcx
    cmp HT_LIMIT(%rbx),%rcx
    jae .Lbad
    mov HT_ENDS(%rbx),%rdi
    mov (%rdi,%rcx,8),%rdx
    cmp HT_ROOM(%rbx),%rdx
    jae .Lbad
    mov HT_CELLS(%rbx),%rsi
    mov %r14,(%rsi,%rdx,8)
    inc %rdx
    mov %rdx,8(%rdi,%rcx,8)
    inc %rcx
    mov %rcx,HT_NTHMS(%rbx)
    movq $0,HT_FRESH(%rbx)
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret

/* Borrow the same goal comparator with five private context fields. */
.Lmatch:
    mov HT_TMS(%rbx),%rdx
    mov (%rdx,%rax,8),%rax
    sub $368,%rsp
    mov HT_NAMES(%rbx),%rdx
    mov %rdx,HT_NAMES(%rsp)
    mov HT_TYPES(%rbx),%rdx
    mov %rdx,HT_TYPES(%rsp)
    mov HT_TERMS(%rbx),%rdx
    mov %rdx,HT_TERMS(%rsp)
    mov (%rsi),%rdx
    mov %rdx,HT_GOAL(%rsp)
    mov 8(%rsi),%rdx
    mov %rdx,HT_GOAL_WORDS(%rsp)
    mov %rsp,%rdi
    call .Lgate-15185+6691
    add $368,%rsp
    ret

/* The inner handler returns to byte 54. Validate the binder/source
   names of f, F and S before the next record becomes visible. */
.Lpost:
    test %rax,%rax
    je .Lexit
    mov HT_LAST_TAG(%rbx),%rdx
    cmp $102,%rdx
    je .Labs
    cmp $70,%rdx
    je .Labstract
    cmp $83,%rdx
    jne .Lresume
    mov HT_IDS(%rbx),%rsi
    mov HT_NIDS(%rbx),%rcx
.Lpair:
    test %rcx,%rcx
    je .Lresume
    mov (%rsi),%rax
    add $16,%rsi
    sub $2,%rcx
    jmp .Lslotvar
.Labstract:
    mov HT_LEFT(%rbx),%rax
    xor %ecx,%ecx
.Lslotvar:
    mov HT_TMS(%rbx),%rdx
    mov (%rdx,%rax,8),%rax
    shr $32,%rax
    jmp .Lvar
.Labs:
    mov HT_NTMS(%rbx),%rax
    mov HT_TMS(%rbx),%rdx
    mov -8(%rdx,%rax,8),%rax
    shr $32,%rax
    mov HT_TERMS(%rbx),%rdx
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    shr $31,%rax
    and $0x7fffffff,%eax
    xor %ecx,%ecx
.Lvar:
    mov HT_TERMS(%rbx),%rdx
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%rdx
    shr $62,%rdx
    jne .Lfail
    shr $31,%rax
    mov HT_NAMES(%rbx),%rdx
    dec %rax
    shl $4,%rax
    cmpb $118,(%rdx,%rax)
    je .Lpair
.Lfail:
    xor %eax,%eax
.Lexit:
    jmp .Lgate-15185+81
.Lresume:
    jmp .Lgate-15185+59
.Lslot:
    .incbin "build/slotcode.bin"
.Lqualified:
    .incbin "build/wrapq.bin"
.Lscheme:
    .incbin "build/rawscheme.bin"
    .incbin "build/rawflex.bin"
    .incbin "build/rawequation.bin"
    .incbin "build/rawdefhead.bin"
    .incbin "build/rawseal.bin"

/* An X! must be followed immediately by t! and a newline. Match
   the most recent term against each permitted typed statement.
   The common publication path still checks both archive limits. */
.Lupper:
    movq $0,HT_FRESH(%rbx)
    cmp $88,%rdx
    jne .Linner
    cmpq $0,HT_WAIT(%rbx)
    jne .Lxbad
    cmp $1,%rsi
    jne .Lxbad
    cmpb $33,(%rdi)
    jne .Lxbad
    cmp $3,%r13
    jb .Lxbad
    cmpb $116,(%r12)
    jne .Lxbad
    cmpb $33,1(%r12)
    jne .Lxbad
    cmpb $10,2(%r12)
    jne .Lxbad
    mov HT_NTMS(%rbx),%rax
    test %rax,%rax
    je .Lxbad
    dec %rax
    push %rax
    lea HT_ETA(%rbx),%rsi
    call .Lmatch
    pop %r14
    test %rax,%rax
    jne .Lxok
    mov %r14,%rax
    push %rax
    lea HT_SELECT(%rbx),%rsi
    call .Lmatch
    pop %r14
    test %rax,%rax
    jne .Lxok
    mov %r14,%rax
    push %rax
    lea HT_INFINITY(%rbx),%rsi
    call .Lmatch
    pop %r14
    test %rax,%rax
    je .Lxbad
.Lxok:
    add $3,%r12
    sub $3,%r13
    jmp .Lpublish
.Lxbad:
    jmp .Lbad
.size ht_opaquegate,.-ht_opaquegate
.section .note.GNU-stack,"",@progbits
