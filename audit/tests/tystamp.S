.text
.global test_tystamp
.type test_tystamp,@function
test_tystamp:
    push %rbx
    push %r15
    sub $8,%rsp
    mov %rdi,%rbx
    mov %rsi,%r15
    mov %rsi,%rax
    mov %rdx,%r11
    call ht_tystamp@PLT
    add $8,%rsp
    pop %r15
    pop %rbx
    ret
.size test_tystamp, .-test_tystamp
.section .note.GNU-stack,"",@progbits
