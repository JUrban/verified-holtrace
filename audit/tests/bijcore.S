.text
.global test_bijcore
.type test_bijcore,@function
test_bijcore:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdi,%rbx
    mov %rsi,%r14
    mov %rdx,%r15
    mov %rcx,%r11
    call .Lcore
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Lcore:
    .incbin "build/bijcore.bin"
.size test_bijcore,.-test_bijcore
.section .note.GNU-stack,"",@progbits
