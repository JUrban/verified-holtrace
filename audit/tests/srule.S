.text
.global try_srule
.type try_srule,@function
try_srule:
    push %rbp
    push %rbx
    push %r14
    push %r15
    mov %rdi,%rbx
    call .Lrule
    pop %r15
    pop %r14
    pop %rbx
    pop %rbp
    ret
.size try_srule, .-try_srule
.section .ht_srule,"ax",@progbits
.Lrule:
    .incbin "build/rawsrule.bin"
.section .note.GNU-stack,"",@progbits
