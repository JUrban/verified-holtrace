.text
.global test_tvargs
.type test_tvargs,@function
test_tvargs:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    mov %rdi,%rbx
    mov %rsi,%r13
    mov %rdx,%r12
    mov %rcx,%rbp
    call .Largs
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.Largs:
    .incbin "build/tvargs.bin"
.size test_tvargs,.-test_tvargs
.section .note.GNU-stack,"",@progbits
