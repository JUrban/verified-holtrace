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
.global header_test
.type header_test,@function
header_test:
    push %rdx
    call ht_header@PLT
    pop %rcx
    mov %rdi,(%rcx)
    ret
.size header_test, .-header_test
.section .note.GNU-stack,"",@progbits
