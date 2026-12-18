.text
.global test_tyresolve
.type test_tyresolve,@function
test_tyresolve:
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
    call ht_tyresolve@PLT
    add $8,%rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.size test_tyresolve, .-test_tyresolve
.section .note.GNU-stack,"",@progbits
