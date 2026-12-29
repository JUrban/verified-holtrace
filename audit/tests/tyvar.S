/* Capture the third internal result (R11) for differential testing. */
.text
.global tyvar_test
.type tyvar_test,@function
tyvar_test:
    .rept 7
    mov 56(%rsp),%rax
    push %rax
    .endr
    call ht_tyvar@PLT
    add $56,%rsp
    mov 64(%rsp),%r8
    mov %r11,(%r8)
    ret
.size tyvar_test, .-tyvar_test
.section .note.GNU-stack,"",@progbits
