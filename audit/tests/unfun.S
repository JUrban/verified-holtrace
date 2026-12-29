/* Return the two IDs in the standard pair of C result registers. */
.text
.global unfun_test
.type unfun_test,@function
unfun_test:
    sub $8,%rsp
    call ht_unfun@PLT
    add $8,%rsp
    mov %rcx,%rdx
    ret
.size unfun_test, .-unfun_test
.section .note.GNU-stack,"",@progbits
