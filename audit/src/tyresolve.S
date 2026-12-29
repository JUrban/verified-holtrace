/* Resolve an application of an introduced operator or ind.
   RDI/RSI are the b payload. RBX is the extended context, R12 points
   to scratch with two prefix words then R15 argument words.
   Return a canonical type ID or zero. Leave wire slots untouched. */
#include "typed.h"
.text
.global ht_tyresolve
.type ht_tyresolve,@function
ht_tyresolve:
    lea 16(%r12),%rbp
    call .Lread
    test %rax,%rax
    je .Lbad
    mov HT_OPS(%rbx),%rdx
    mov HT_NOPS(%rbx),%rcx
    mov %r13,%r8
    call .Llookup
    test %rax,%rax
    je .Lbad
    mov HT_TYPE_MARKER(%rbx),%rdx
    mov %rdx,(%r12)
    mov %rax,8(%r12)
    mov %r12,%rbp
    lea 2(%r13),%r11
    xor %ecx,%ecx
.Lchain:
    .incbin "build/tychain.bin"
.Lbad:
    xor %eax,%eax
    ret
.Llookup:
    .incbin "build/tylookup.bin"
.Lread:
    .incbin "build/tyread.bin"
.size ht_tyresolve, .-ht_tyresolve
.section .note.GNU-stack,"",@progbits
