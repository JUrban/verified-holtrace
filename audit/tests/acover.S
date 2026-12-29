.text
.global test_acover
.type test_acover,@function
test_acover:
    push %rbp
    push %r14
    push %r15
    call .Lmatch
    pop %r15
    pop %r14
    pop %rbp
    ret
.Lmatch:
    .incbin "build/acover.bin"
.size test_acover,.-test_acover
.section .note.GNU-stack,"",@progbits
