.text
.global test_mention
.type test_mention,@function
test_mention:
    push %rbp
    push %r14
    push %r15
    mov %rcx,%r8
    call .Lmatch
    pop %r15
    pop %r14
    pop %rbp
    ret
.Lmatch:
    .incbin "build/mention.bin"
.size test_mention,.-test_mention
.section .note.GNU-stack,"",@progbits
