.text
.global test_ascheme
.type test_ascheme,@function
test_ascheme:
    push %rbx
    push %r14
    push %r15
    push %r9
    sub $8,%rsp
    mov %rdi,%rbx
    mov %rsi,%rax
    mov %rdx,%r11
    mov %rcx,%r14
    mov %r8,%r15
    call ht_ascheme@PLT
    add $8,%rsp
    pop %r9
    mov %r11,(%r9)
    mov %r14,8(%r9)
    mov %r15,16(%r9)
    pop %r15
    pop %r14
    pop %rbx
    ret
.size test_ascheme, .-test_ascheme
.section .note.GNU-stack,"",@progbits
