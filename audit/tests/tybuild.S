/* C adapters for internal type construction. */
.text
.global test_tybuild
.type test_tybuild,@function
test_tybuild:
    push %rbx
    mov %rdi,%rbx
    mov %rsi,%rcx
    call ht_tybuild@PLT
    pop %rbx
    ret
.size test_tybuild, .-test_tybuild
.global test_tychain
.type test_tychain,@function
test_tychain:
    push %rbx
    push %rbp
    sub $8,%rsp
    mov %rdi,%rbx
    mov %rsi,%rbp
    mov %rdx,%r11
    xor %ecx,%ecx
    call ht_tychain@PLT
    add $8,%rsp
    pop %rbp
    pop %rbx
    ret
.size test_tychain, .-test_tychain
.section .note.GNU-stack,"",@progbits
