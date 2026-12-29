/* Compare a locally nameless term with a proposed INST_TYPE image.
   RDI projected records, RSI named records, R8 type records. RDX points
   at RCX pairs of source and replacement type IDs. R9 and R10 carry
   the source and candidate roots. No variable renaming or allocation. */
.text
.global ht_tmatch
.type ht_tmatch,@function

/* Each pending pair is tagged with the kind of its left child.
   The right children are compared first. */
.macro children kind, next
    cmp $393216,%r14
    jae .Lbad
    shr $31,%r11
    and $0x7fffffff,%r11d
    shr $31,%rax
    and $0x7fffffff,%eax
    shl $31,%r11
    add %rax,%r11
.if \kind
    bts $62,%r11
.endif
    mov %r11,(%r15,%r14,8)
    inc %r14
    and $0x7fffffff,%r9d
    and $0x7fffffff,%r10d
    jmp \next
.endm

ht_tmatch:
    lea -3145728(%rsp),%r15
    xor %r14d,%r14d
    /* A shared hypothesis in pruned Fermat takes 20,389,425 visits. */
    mov $67108864,%ebp
.Lterm:
    test %rbp,%rbp
    je .Lbad
    dec %rbp
    dec %r9
    shl $4,%r9
    mov (%rdi,%r9),%r11
    dec %r10
    shl $4,%r10
    mov (%rdi,%r10),%rax
    mov %r11,%r9
    mov %rax,%r10
    shr $62,%r9
    shr $62,%r10
    cmp %r9,%r10
    jne .Lbad
    cmp $2,%r9
    je .Lapp
    cmp $3,%r9
    je .Llam
    test %r9,%r9
    jne .Lconstant

    /* Bound indices stay unchanged. Free leaves refer to named keys. */
    mov %r11,%r9
    mov %rax,%r10
    shr $31,%r9
    shr $31,%r10
    test %r9,%r9
    jne .Lfree
    cmp %r11,%rax
    jne .Lbad
    jmp .Ldone
.Lfree:
    test %r10,%r10
    je .Lbad
.Lvariable:
    dec %r9
    shl $4,%r9
    mov (%rsi,%r9),%r11
    dec %r10
    shl $4,%r10
    mov (%rsi,%r10),%rax
    mov %r11,%r9
    shr $62,%r9
    test %r9,%r9
    jne .Lbad
.Lconstant:
    mov %r11,%r9
    mov %rax,%r10
    shr $31,%r11
    shr $31,%rax
    cmp %r11,%rax
    jne .Lbad
    and $0x7fffffff,%r9d
    and $0x7fffffff,%r10d
    jmp .Ltype
.Lapp:
    mov %r11,%r9
    mov %rax,%r10
    children 0,.Lterm
.Llam:
    mov %r11,%r9
    mov %rax,%r10
    children 1,.Lterm

.Ltype:
    test %rbp,%rbp
    je .Lbad
    dec %rbp
    mov %r9,%rax
    dec %rax
    shl $4,%rax
    mov (%r8,%rax),%r11
    mov %r11,%rax
    shr $62,%rax
    test %rax,%rax
    je .Lsame
    cmp $1,%rax
    je .Llookup
    dec %r10
    shl $4,%r10
    mov (%r8,%r10),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lbad
.Lfun:
    mov %r11,%r9
    mov %rax,%r10
    children 1,.Ltype
.Llookup:
    mov %rdx,%rax
    mov %rcx,%r11
.Lnext:
    test %r11,%r11
    je .Lsame
    cmp (%rax),%r9
    je .Lfound
    add $16,%rax
    dec %r11
    jmp .Lnext
.Lfound:
    mov 8(%rax),%r9
.Lsame:
    cmp %r9,%r10
    jne .Lbad
.Ldone:
    test %r14,%r14
    je .Lok
    dec %r14
    mov (%r15,%r14,8),%r9
    mov %r9,%r10
    mov %r9,%r11
    shr $31,%r9
    and $0x7fffffff,%r9d
    and $0x7fffffff,%r10d
    shr $62,%r11
    jne .Ltype
    jmp .Lterm
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.size ht_tmatch, .-ht_tmatch
.section .note.GNU-stack,"",@progbits
