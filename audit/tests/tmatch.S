.text
.global try_tmatch
.type try_tmatch,@function
try_tmatch:
    mov 8(%rsp),%r10
    push %rbp
    push %r14
    push %r15
    call .Lmatch
    pop %r15
    pop %r14
    pop %rbp
    ret
.size try_tmatch, .-try_tmatch
.section .ht_tmatch,"ax",@progbits
.Lmatch:
    .incbin "build/rawtmatch.bin"
.section .note.GNU-stack,"",@progbits
