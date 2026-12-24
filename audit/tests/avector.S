.text
.global test_avector
.type test_avector,@function
test_avector:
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
    .incbin "build/avector.bin"
.size test_avector,.-test_avector
.section .note.GNU-stack,"",@progbits
