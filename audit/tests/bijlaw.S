.text
.global test_bijlaw
.type test_bijlaw,@function
test_bijlaw:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdi,%rbx
    mov %rsi,%r14
    mov %rdx,%r15
    mov %rcx,%r11
    mov %r8,%rax
    mov %r9,%rcx
    mov 64(%rbx),%rdx
    call .Llaw
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Llaw:
    .incbin "build/bijlaw.bin"
.size test_bijlaw,.-test_bijlaw
.section .note.GNU-stack,"",@progbits
