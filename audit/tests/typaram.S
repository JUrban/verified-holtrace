/* Adapt the internal operand loop to the C calling convention. */
.text
.global test_typaram
.type test_typaram,@function
test_typaram:
    push %rbx
    push %rbp
    push %r14
    push %r15
    push %r9
    mov %rdx,%rbx
    mov %rcx,%rbp
    mov %r8,%r15
    lea (%rdi,%rsi),%r14
    call ht_typaram@PLT
    pop %r9
    mov %rdi,(%r9)
    mov %rsi,8(%r9)
    pop %r15
    pop %r14
    pop %rbp
    pop %rbx
    ret
.size test_typaram, .-test_typaram
.section .note.GNU-stack,"",@progbits
