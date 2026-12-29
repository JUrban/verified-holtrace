.text
.global test_bijselect
.type test_bijselect,@function
test_bijselect:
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
    .incbin "build/bijselect.bin"
.size test_bijselect,.-test_bijselect
.section .note.GNU-stack,"",@progbits
