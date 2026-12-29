/* System V register convention. The caller appends the handler exactly
   at .Ldispatch. Arguments there are payload, length, opcode, context.
   Opcode 0 calls the final target check with a zero-length payload.
   A zero handler return rejects immediately. */
.text
.global ht_drive
.type ht_drive,@function
ht_drive:
.Ldrive_start:
    push %rbx
    push %r12
    push %r13
    mov %rdx,%rbx
    call .Lheader
    cmp $-1,%rax
    je .Lreject
    mov %rax,%rsi
.Lnext:
    test %rsi,%rsi
    je .Ldone
    call .Ldrive_start+1012
    test %rax,%rax
    je .Lexit
    mov %rcx,%r12
    mov %rdx,%r13
    mov %rax,%rdx
    mov %rbx,%rcx
#ifdef HT_TYPED_DRIVER
    call .Ldrive_start+191
#elif defined(HT_OPAQUE)
    call .Ldrive_start+15185
#elif defined(HT_EXPORTS_DRIVER)
    call .Ldrive_start+14603
#else
    call .Ldispatch
#endif
#ifdef HT_OPAQUE
    jmp .Ldrive_start+15190
#else
    test %rax,%rax
    je .Lexit
#endif
    mov %r12,%rdi
    mov %r13,%rsi
    jmp .Lnext
.Ldone:
    xor %edx,%edx
    mov %rbx,%rcx
#ifdef HT_TYPED_DRIVER
    call .Ldrive_start+25720
#elif defined(HT_OPAQUE)
    call .Ldrive_start+15185
#else
    call .Ldispatch
#endif
    jmp .Lexit
.Lreject:
    xor %eax,%eax
.Lexit:
    pop %r13
    pop %r12
    pop %rbx
    ret
.Lheader:
    .incbin "build/headercode.bin"
.Lrecord:
    .incbin "build/frame-byte.bin"
.Ldispatch:
.size ht_drive, .-ht_drive
.section .note.GNU-stack,"",@progbits
