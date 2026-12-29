/* Continuation after an e or f handler. Drop its six stack arguments
   and recover the declaration count saved above them. */
.text
.global ht_finish
.type ht_finish,@function
ht_finish:
    add $48,%rsp
    pop %rsi
    mov 8(%rsp),%rdi
    mov 32(%rsp),%r8
    mov 56(%rsp),%rcx
    .incbin "build/emitcode.bin"
.size ht_finish, .-ht_finish
.section .note.GNU-stack,"",@progbits
