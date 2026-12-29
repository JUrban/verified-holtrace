.text
.global try_sets
.type try_sets,@function
try_sets:
    push %rbp
    push %r14
    push %r15
    call ht_sets
    pop %r15
    pop %r14
    pop %rbp
    ret
.size try_sets, .-try_sets
.section .ht_sets,"ax",@progbits
.type ht_sets,@function
ht_sets:
    .incbin "build/rawsets.bin"
.size ht_sets, .-ht_sets
.section .note.GNU-stack,"",@progbits
