/* Form both expected abstraction keys from the binder and the
   corresponding parent sides. Require the exact named forms. */
.text
.global ht_absmatch
.type ht_absmatch,@function
ht_absmatch:
    mov $3,%r10d
    shl $31,%r10
    add %rcx,%r10
    shl $31,%r10
    add %r10,%r8
    add %r10,%r9
    dec %r14
    shl $4,%r14
    cmp %r8,(%rdx,%r14)
    jne .Lno
    dec %r15
    shl $4,%r15
    cmp %r9,(%rdx,%r15)
    je .Lok
.Lno:
    xor %eax,%eax
    ret
.Lok:
.size ht_absmatch, .-ht_absmatch
.section .note.GNU-stack,"",@progbits
