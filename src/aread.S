/* A payload at RDI, length RSI. RBX is the context, R13 points to
   the descriptor rows and RCX is their capacity. The amount consumed
   by the three index reads determines the descriptor start. */
.text
.global ht_aread
.type ht_aread,@function
ht_aread:
    lea (%rdi,%rsi),%r12
    push %rcx
    call .Lahead
    pop %rcx
    test %rax,%rax
    je .Lreject
    mov %r12,%rdi
    mov %r15,%rsi
    sub %rsi,%rdi
    mov %r13,%rdx
    .incbin "build/descriptor.bin"
.Lreject:
    ret
.Lahead:
    .incbin "build/rahead.bin"
.size ht_aread, .-ht_aread
.section .note.GNU-stack,"",@progbits
