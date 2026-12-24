.text
.global try_sbind
.type try_sbind,@function
try_sbind:
    push %r14
    push %r15
    mov %r8,%r9
    call .Lbind
    pop %r15
    pop %r14
    ret
.size try_sbind, .-try_sbind
.section .ht_sbind,"ax",@progbits
.Lbind:
    .incbin "build/rawsbind.bin"
    mov %r8,%rax
    bts $32,%rax
    ret
.section .note.GNU-stack,"",@progbits
