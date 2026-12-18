/* A payload RDI/RSI, context RBX, decoded rows R13, capacity RCX,
   parameter scratch R15. On success leave both slots and the rows
   available, R12 = arity and R11 = the interned parameter type. */
.text
.global ht_ajoin
.type ht_ajoin,@function
ht_ajoin:
    push %r15
    call .Lintro
    pop %rdi
    test %rax,%rax
    je .Lreject
    sub $3,%r12
    add $48,%r13
    call .Lparam
    sub $48,%r13
.Lreject:
    ret
.Lintro:
    .incbin "build/aintro.bin"
.Lparam:
    .incbin "build/aparam.bin"
.size ht_ajoin,.-ht_ajoin
.section .note.GNU-stack,"",@progbits
