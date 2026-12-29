/* RBX = context, RDI = payload, RSI = length. Check the theorem slot
   and intern the nonempty suffix. Store a one-based theorem reference
   at its one-based name ID. Do not disturb a pending inference. */
#include "exports.h"
.text
.global ht_slash
.type ht_slash,@function
ht_slash:
    lea (%rdi,%rsi),%rax
    push %rax
    mov HT_NTHMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    pop %rdi
    cmp $-1,%rdx
    je .Lreject
    sub %rdx,%rdi
    mov %rdx,%rsi
    push %rax
    mov HT_LABELS(%rbx),%rdx
    mov HT_LABEL_COUNT(%rbx),%rcx
    mov HT_LABEL_CAP(%rbx),%r8
    mov HT_LABEL_HEADS(%rbx),%r9
    call .Lname
    pop %rcx
    test %rax,%rax
    je .Lreject
    mov HT_EXPORTS(%rbx),%rdi
    cmpq $0,(%rdi,%rax,8)
    jne .Lreject
    inc %rcx
    mov %rcx,(%rdi,%rax,8)
    mov %rdx,HT_LABEL_COUNT(%rbx)
    mov $1,%eax
    ret
.Lreject:
    xor %eax,%eax
    ret
.Lslot:
    .incbin "build/slotcode.bin"
.Lname:
    .incbin "build/namecode.bin"
.size ht_slash, .-ht_slash
.section .note.GNU-stack,"",@progbits
