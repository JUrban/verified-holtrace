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
.global record_test
.type record_test,@function
record_test:
    push %rdx
    call ht_record32@PLT
    pop %r8
    mov %rdi,(%r8)
    mov %rsi,8(%r8)
    mov %rcx,16(%r8)
    ret
.size record_test, .-record_test
.section .note.GNU-stack,"",@progbits
