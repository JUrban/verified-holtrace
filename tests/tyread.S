.text
.global test_tyread
.type test_tyread,@function
test_tyread:
    push %rbx
    push %rbp
    push %r13
    push %r14
    push %r15
    sub $8,%rsp
    push %r9
    mov %rdx,%rbx
    mov %rcx,%rbp
    mov %r8,%r15
    call ht_tyread@PLT
    pop %r9
    add $8,%rsp
    mov %rdi,(%r9)
    mov %rsi,8(%r9)
    mov %r13,16(%r9)
    pop %r15
    pop %r14
    pop %r13
    pop %rbp
    pop %rbx
    ret
.size test_tyread, .-test_tyread
.section .note.GNU-stack,"",@progbits
