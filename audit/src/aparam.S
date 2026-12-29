/* RBX context, RBP predicate slot, R13 first parameter row,
   R12 parameter count, RDI temporary array of that many words.
   Return zero to reject or one and the parameter type ID in R11. */
.text
.global ht_aparam
.type ht_aparam,@function
ht_aparam:
    push %r14
    push %rbp
    mov %rdi,%rbp
    call .Lvector
    test %rax,%rax
    je .Lreject
    mov (%rsp),%rbp
    push %rax
    call .Lcheck
    pop %r11
.Lreject:
    pop %rbp
    pop %r14
    ret
.Lcheck:
    .incbin "build/apcheck.bin"
.Lvector:
    .incbin "build/avector.bin"
.size ht_aparam,.-ht_aparam
.section .note.GNU-stack,"",@progbits
