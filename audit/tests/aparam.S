.text
.global test_aparam
.type test_aparam,@function
test_aparam:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    mov %rdi,%rbx
    mov %rsi,%r13
    mov %rdx,%r12
    mov %rcx,%rdi
    mov %r8,%rbp
    call .Lcheck
    test %rax,%rax
    cmovne %r11,%rax
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.Lcheck:
    .incbin "build/aparam.bin"
.size test_aparam,.-test_aparam
.section .note.GNU-stack,"",@progbits
