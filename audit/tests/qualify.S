/* Map System V argument seven to the internal namespace register. */
.text
.global test_qualify
.type test_qualify,@function
test_qualify:
    push %r14
    mov 16(%rsp),%r14
    call .Lqualify
    pop %r14
    ret
.Lqualify:
    .incbin "build/qualifycode.bin"
.size test_qualify, .-test_qualify
.section .note.GNU-stack,"",@progbits
