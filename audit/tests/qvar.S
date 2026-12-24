/* Internal wrapper uses RBX for the context and R14 for the prefix. */
.text
.global test_qvar
.type test_qvar,@function
test_qvar:
    push %rbx
    push %r14
    mov %rdx,%rbx
    mov %rcx,%r14
    call .Lwrap
    pop %r14
    pop %rbx
    ret
.Lwrap:
    .incbin "build/wrapq.bin"
.size test_qvar,.-test_qvar
.section .note.GNU-stack,"",@progbits
