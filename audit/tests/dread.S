.text
.global test_dread
.type test_dread,@function
test_dread:
    push %rbx
    mov %rdx,%rbx
    call .Lread
    pop %rbx
    ret
.Lread:
    .incbin "build/dread.bin"
.size test_dread,.-test_dread
.section .note.GNU-stack,"",@progbits
