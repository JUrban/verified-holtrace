.text
.global test_tyextend
.type test_tyextend,@function
test_tyextend:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    sub $8,%rsp
    mov %rdx,%rbx
    mov %rcx,%r12
    mov %r8,%r15
    call ht_tyextend@PLT
    add $8,%rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.size test_tyextend, .-test_tyextend
.section .note.GNU-stack,"",@progbits
