.text
.global test_bijapp
.type test_bijapp,@function
test_bijapp:
    push %rbp
    push %rbx
    push %r14
    push %rcx
    mov %rdi,%rbx
    mov %rdx,%r8
    call .Lapp
    pop %rdi
    mov %r8,(%rdi)
    mov %rcx,8(%rdi)
    pop %r14
    pop %rbx
    pop %rbp
    ret
.Lapp:
    .incbin "build/bijapp.bin"
.size test_bijapp,.-test_bijapp
.section .note.GNU-stack,"",@progbits
