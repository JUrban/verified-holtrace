.text
.global try_unique
.type try_unique,@function
try_unique:
    mov %rcx,%r10
    mov %r8,%r11
    mov %rdx,%r9
    .incbin "build/rawunique.bin"
    mov $1,%eax
    ret
.size try_unique, .-try_unique
.section .note.GNU-stack,"",@progbits
