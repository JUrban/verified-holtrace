/* Test adapter for the extra result in RCX. */
.text
.global duo_test
.type duo_test,@function
duo_test:
    push %r9
    call ht_duo32@PLT
    pop %r9
    mov %rcx,(%r9)
    ret
.size duo_test, .-duo_test
.global pair_test
.type pair_test,@function
pair_test:
    push %r9
    call ht_pair32@PLT
    pop %r9
    mov %rcx,(%r9)
    ret
.size pair_test, .-pair_test
.global args_test
.type args_test,@function
args_test:
    push 8(%rsp)
    call ht_args32@PLT
    add $8,%rsp
    mov 16(%rsp),%r9
    mov %rcx,(%r9)
    ret
.size args_test, .-args_test
.section .note.GNU-stack,"",@progbits
