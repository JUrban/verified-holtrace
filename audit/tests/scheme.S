.text
.global test_scheme
.type test_scheme,@function
test_scheme:
    push %rbp
    push %r14
    push %r15
    call .Lmatch
    pop %r15
    pop %r14
    pop %rbp
    ret
.Lmatch:
    .incbin "build/rawscheme.bin"
.size test_scheme,.-test_scheme
.section .note.GNU-stack,"",@progbits
