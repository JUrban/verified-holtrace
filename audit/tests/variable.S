/* Capture the count of distinct suffixes held in R11. */
.text
.global variable_test
.type variable_test,@function
variable_test:
    .rept 11
    mov 88(%rsp),%rax
    push %rax
    .endr
    call ht_variable@PLT
    add $88,%rsp
    mov 96(%rsp),%r8
    mov %r11,(%r8)
    ret
.size variable_test, .-variable_test
.section .note.GNU-stack,"",@progbits
