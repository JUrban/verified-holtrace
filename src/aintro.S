/* Read A and check P : ty -> bool. Preserve the field count in R12
   for the checks on names and on the type variables of P. */
.text
.global ht_aintro
.type ht_aintro,@function
ht_aintro:
    call .Lread
    test %rax,%rax
    je .Lreject
    mov %rax,%r12
    .incbin "build/apred.bin"
.Lreject:
    ret
.Lread:
    .incbin "build/aread.bin"
.size ht_aintro, .-ht_aintro
.section .note.GNU-stack,"",@progbits
