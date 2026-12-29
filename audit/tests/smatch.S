.text
.global try_smatch
.type try_smatch,@function
try_smatch:
    mov 8(%rsp),%r10
    push %rbp
    push %r14
    push %r15
    call .Lmatch
    pop %r15
    pop %r14
    pop %rbp
    ret
.size try_smatch, .-try_smatch
.section .ht_smatch,"ax",@progbits
.Lmatch:
    .incbin "build/rawsmatch.bin"
.section .note.GNU-stack,"",@progbits
