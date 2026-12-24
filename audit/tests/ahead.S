/* Adapt the private entry to the C calling convention. */
.text
.global test_ahead
.type test_ahead,@function
test_ahead:
    push %rbx
    push %r14
    push %r15
    push %rbp
    push %rcx
    mov %rdx,%rbx
    call ht_ahead@PLT
    pop %rcx
    mov %r14,(%rcx)
    mov %rbp,8(%rcx)
    mov %rsi,16(%rcx)
    mov %r15,24(%rcx)
    pop %rbp
    pop %r15
    pop %r14
    pop %rbx
    ret
.size test_ahead, .-test_ahead
.section .note.GNU-stack,"",@progbits
