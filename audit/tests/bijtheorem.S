.text
.global test_bijtheorem
.type test_bijtheorem,@function
test_bijtheorem:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdx,%rbx
    call .Lselect
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Lselect:
    .incbin "build/bijtheorem.bin"
.size test_bijtheorem,.-test_bijtheorem
.section .note.GNU-stack,"",@progbits
