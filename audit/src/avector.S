/* R13 first parameter row, R12 count, RBP array, RBX context.
   Reject unordered or unknown variables before modifying the graph.
   On success return the canonical type for the parameter spine. */
.text
.global ht_avector
.type ht_avector,@function
ht_avector:
    mov %r13,%rdi
    mov %r12,%rsi
    call .Lorder
    test %rax,%rax
    je .Lbad
    call .Largs
    test %rax,%rax
    jne .Lchain
.Lbad:
    ret
.Lchain:
    .incbin "build/tychain.bin"
.Lorder:
    .incbin "build/ordered.bin"
.Largs:
    .incbin "build/tvargs.bin"
.size ht_avector,.-ht_avector
.section .note.GNU-stack,"",@progbits
