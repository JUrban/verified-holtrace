.text
.global test_bijclaim
.type test_bijclaim,@function
test_bijclaim:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdi,%rbx
    mov %rsi,%r14
    mov %rdx,%rax
    call .Lclaim
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Lclaim:
    .incbin "build/bijclaim.bin"
.size test_bijclaim,.-test_bijclaim
.section .note.GNU-stack,"",@progbits
