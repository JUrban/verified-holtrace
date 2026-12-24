.text
.global try_weave
.type try_weave,@function
try_weave:
    push %rbp
    push %r14
    push %r15
    mov 32(%rsp),%r10
    mov 40(%rsp),%r11
    movq 48(%rsp),%xmm0
    mov 56(%rsp),%r15
    call ht_weave
    pop %r15
    pop %r14
    pop %rbp
    ret
.size try_weave, .-try_weave
.section .note.GNU-stack,"",@progbits
