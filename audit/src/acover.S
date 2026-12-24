/* Check closure and exact type-variable coverage for an A predicate.
   RDI types, RSI terms, RDX names, RCX parameter spine, R8 predicate.
   The spine is Tyvar v1 -> ... -> Tyvar vn -> Bool. During each call
   R12 holds the remaining suffix. The two walks reuse the same stack. */
.text
.global ht_acover
.type ht_acover,@function
ht_acover:
    push %r12
    push %r8
    push %rsi
    push %rdi
    mov %rcx,%r12
    call .Lseal
    jmp .Ltest
.Lvar:
    mov %r10,%rdx
    shr $31,%rdx
    and $0x7fffffff,%edx
    mov %r10,%r12
    and $0x7fffffff,%r12d
    mov 8(%rsp),%rsi
    mov 16(%rsp),%r8
    call .Lmention
.Ltest:
    test %rax,%rax
    je .Ldone
    mov (%rsp),%rdi
    mov %r12,%r10
    dec %r10
    shl $4,%r10
    mov (%rdi,%r10),%r10
    test %r10,%r10
    js .Lvar
.Ldone:
    add $24,%rsp
    pop %r12
    ret
.Lmention:
    .incbin "build/mention.bin"
.Lseal:
    .incbin "build/rawseal.bin"
.size ht_acover,.-ht_acover
.section .note.GNU-stack,"",@progbits
