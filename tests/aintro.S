.text
.global test_aintro
.type test_aintro,@function
test_aintro:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    push %r9
    mov %rdx,%rbx
    mov %rcx,%r13
    mov %r8,%rcx
    call ht_aintro@PLT
    pop %r9
    mov %r14,(%r9)
    mov %rbp,8(%r9)
    mov %r15,16(%r9)
    mov %r12,24(%r9)
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.size test_aintro, .-test_aintro
.section .note.GNU-stack,"",@progbits
