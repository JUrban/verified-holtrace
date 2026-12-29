.text
.global test_seal
.type test_seal,@function
test_seal:
    push %rbp
    push %r14
    push %r15
    call .Lmatch
    pop %r15
    pop %r14
    pop %rbp
    ret
.Lmatch:
    .incbin "build/rawseal.bin"
.size test_seal,.-test_seal
.section .note.GNU-stack,"",@progbits
