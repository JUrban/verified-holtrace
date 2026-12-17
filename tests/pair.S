/* Test adapter for the extra result in RCX. */
.text
.global pair_test
.type pair_test,@function
pair_test:
    push %r9
    call ht_pair32@PLT
    pop %r9
    mov %rcx,(%r9)
    ret
.size pair_test, .-pair_test
.section .note.GNU-stack,"",@progbits
