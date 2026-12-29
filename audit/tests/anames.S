.text
.global test_anames
.type test_anames,@function
test_anames:
    push %rbx
    push %r13
    push %rdx
    mov %rdi,%rbx
    mov %rsi,%r13
    mov (%rdx),%r11
    call ht_anames@PLT
    pop %rdx
    mov %r11,(%rdx)
    pop %r13
    pop %rbx
    ret
.size test_anames, .-test_anames
.section .note.GNU-stack,"",@progbits
