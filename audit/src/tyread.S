/* Type constructor header and operands. RDI/RSI are the payload, RBX
   is the live table context, RBP is scratch and R15 its capacity.
   On success R13 is the arity, RDI/RSI identify the operator name. */
#include "layout.h"
.text
.global ht_tyread
.type ht_tyread,@function
ht_tyread:
    lea (%rdi,%rsi),%r14
    mov HT_CLASSES(%rbx),%rdx
    mov %r15,%rcx
    call .Larity
    cmp $-1,%rdx
    je .Lbad
    mov %rax,%r13
    mov %rax,%r15
    mov %rdx,%rsi
    mov %r14,%rdi
    sub %rsi,%rdi
.Lparams:
    .incbin "build/typaram.bin"
.Lbad:
    xor %eax,%eax
    ret
.Larity:
    .incbin "build/tyarity.bin"
.size ht_tyread, .-ht_tyread
.section .note.GNU-stack,"",@progbits
