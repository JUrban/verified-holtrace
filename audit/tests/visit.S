/* Try a scan using the private register convention. */
.text
.global try_visit
.type try_visit,@function
try_visit:
    push %rbp
    push %r14
    push %r15
    mov %rdi,%r11
    mov %r8,%r10
    call .Lvisit
    pop %r15
    pop %r14
    pop %rbp
    ret
.size try_visit, .-try_visit
.section .ht_visit,"ax",@progbits
.Lvisit:
    .incbin "build/rawvisit.bin"
    mov $1,%eax
    ret
.section .note.GNU-stack,"",@progbits
