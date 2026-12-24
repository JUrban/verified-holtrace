.text
.global test_bijpublish
.type test_bijpublish,@function
test_bijpublish:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdi,%rbx
    mov %rsi,%rax
    call .Lselect
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Lselect:
    .incbin "build/bijpublish.bin"
.size test_bijpublish,.-test_bijpublish
.section .note.GNU-stack,"",@progbits
