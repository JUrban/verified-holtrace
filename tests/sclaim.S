.text
.global try_sclaim
.type try_sclaim,@function
try_sclaim:
    push %rbx
    push %r14
    push %r15
    push %rbp
    mov %r9,%rbx
    mov 40(%rsp),%r9
    mov 48(%rsp),%r11
    mov 56(%rsp),%r10
    mov 64(%rsp),%r14
    call .Lclaim
    pop %rbp
    pop %r15
    pop %r14
    pop %rbx
    ret
.size try_sclaim, .-try_sclaim
.section .ht_sclaim,"ax",@progbits
.Lclaim:
#ifdef HT_TEST_TYPE
    .incbin "build/rawtclaim.bin"
#else
    .incbin "build/rawsclaim.bin"
#endif
.section .note.GNU-stack,"",@progbits
