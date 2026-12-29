.text
.global test_bijuse
.type test_bijuse,@function
test_bijuse:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdx,%rbx
    mov %rcx,%r8
    call .Luse
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Luse:
    .incbin "build/bijuse.bin"
.size test_bijuse,.-test_bijuse
.section .note.GNU-stack,"",@progbits
