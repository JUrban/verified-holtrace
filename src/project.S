/* Extend the projection cache up to named node RSI. Check that the
   children of each compound node are already in the filled prefix. */
#include "project.h"
.text
.global ht_project
.type ht_project,@function
ht_project:
    push %rbx
    push %r12
    push %r13
    mov %rsi,%r12
    mov LP_FILLED(%rdi),%rbx
.Lloop:
    cmp %r12,%rbx
    jae .Lanswer
    mov LP_NAMED(%rdi),%r9
    mov %rbx,%rax
    shl $4,%rax
    mov (%r9,%rax),%rsi
    mov %rsi,%r10
    shr $62,%r10
    test %r10,%r10
    je .Lvar
    xor %edx,%edx
    cmp $1,%r10
#ifdef HT_MASK_PROJECT
    je .Ldirect
#else
    je .Lemit
#endif
    mov LP_CACHE(%rdi),%r8
    mov %esi,%eax
    and $0x7fffffff,%eax
    cmp %ebx,%eax
    ja .Linvalid
    mov (%r8,%rax,4),%eax
    shr $31,%rsi
    and $0x7fffffff,%esi
    cmp %ebx,%esi
    ja .Linvalid
    cmp $3,%r10
    je .Llam
    mov (%r8,%rsi,4),%esi
    mov LP_MASKS(%rdi),%r9
    mov (%r9,%rsi,4),%edx
    or (%r9,%rax,4),%edx
    bts $32,%rsi
    jmp .Lpack
.Llam:
    mov %rsi,%rdx
    dec %rsi
    shl $4,%rsi
    mov (%r9,%rsi),%r13d
    and $0x7fffffff,%r13d
    mov %rax,%rsi
    xor %ecx,%ecx
    mov $LP_FRAMES,%r8d
    call .Lclose
    test %rax,%rax
    je .Lexit
    mov LP_MASKS(%rdi),%r9
    mov (%r9,%rax,4),%edx
#ifdef HT_MASK_PROJECT
    bts $31,%edx
#endif
    mov %r13,%rsi
    mov $3,%ecx
    shl $31,%rcx
    add %rcx,%rsi
.Lpack:
    shl $31,%rsi
    add %rax,%rsi
#ifdef HT_MASK_PROJECT
    jmp .Lclassify
#else
    jmp .Lemit
#endif
.Lvar:
    lea 1(%rbx),%rcx
    mov %rcx,%rsi
    shl $31,%rsi
    mov $1,%edx
    shl %cl,%edx
#ifdef HT_MASK_PROJECT
.Lclassify:
    /* All lambdas raise bit 31. So do some free variables. */
    test %edx,%edx
    js .Lemit
.Ldirect:
    /* The named prefix guarantees freshness. No bucket probe or
       bucket write is needed for this binder-free projection. */
    mov LP_USED(%rdi),%rax
    cmp LP_CAP(%rdi),%rax
    jae .Linvalid
    mov %rax,%r9
    shl $4,%r9
    add LP_RECORDS(%rdi),%r9
    mov %rsi,(%r9)
    movq $0,8(%r9)
    inc %rax
    mov %rax,LP_USED(%rdi)
    mov LP_MASKS(%rdi),%rcx
    mov %edx,(%rcx,%rax,4)
    jmp .Lcache
#endif
.Lemit:
    call .Lintern
    test %rax,%rax
    je .Lexit
.Lcache:
    inc %rbx
    mov LP_CACHE(%rdi),%rcx
    mov %eax,(%rcx,%rbx,4)
    mov %rbx,LP_FILLED(%rdi)
    jmp .Lloop
.Linvalid:
    xor %eax,%eax
    jmp .Lexit
.Lanswer:
    mov LP_CACHE(%rdi),%rcx
    mov (%rcx,%r12,4),%eax
.Lexit:
    pop %r13
    pop %r12
    pop %rbx
    ret
.Lclose:
#ifdef HT_MASK_PROJECT
    .incbin "build/mask_close.bin"
    /* Reuse the copy of the interner at the end of close. */
    .set .Lintern, .-123
    .org 744,0x90
#else
    .incbin "build/rawclose.bin"
.Lintern:
    .incbin "build/rawlintern.bin"
#endif
.size ht_project, .-ht_project
.section .note.GNU-stack,"",@progbits
