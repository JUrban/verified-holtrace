.text
.global line_test
.type line_test,@function
line_test:
    push %rdx
    call ht_line@PLT
    pop %rcx
    mov %rdi,(%rcx)
    ret
.size line_test, .-line_test
.section .note.GNU-stack,"",@progbits
