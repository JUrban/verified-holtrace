.text
.global test_acheck
.type test_acheck,@function
test_acheck:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    push %r9
    mov %rdx,%rbx
    mov %rcx,%r13
    lea (%r8,%r8),%rax
    lea (%r13,%rax,8),%r15
    mov %r8,%rcx
    call ht_acheck@PLT
    pop %r9
    mov %r14,(%r9)
    mov %rbp,8(%r9)
    mov %r11,16(%r9)
    mov %r12,24(%r9)
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.size test_acheck, .-test_acheck
.section .note.GNU-stack,"",@progbits
