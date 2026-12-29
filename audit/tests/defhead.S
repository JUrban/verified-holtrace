.text
.global test_defhead
.type test_defhead,@function
test_defhead:
    push %rbp
    push %r14
    push %r15
    mov %r8,%rax
    mov %r9,%r11
    call .Ltest
    test %rax,%rax
    je .Ldone
    mov 32(%rsp),%rdx
    mov %r8,(%rdx)
    mov %rcx,8(%rdx)
    mov %r14,16(%rdx)
.Ldone:
    pop %r15
    pop %r14
    pop %rbp
    ret
.Ltest:
    .incbin "build/rawequation.bin"
    .incbin "build/rawdefhead.bin"
.size test_defhead,.-test_defhead
.section .note.GNU-stack,"",@progbits
