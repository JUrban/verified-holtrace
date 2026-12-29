/* Type-check a c name from the subset directory. RBX is the context,
   RDI/RSI are the raw name slice and R8 is the requested type ID. */
#include "typed.h"
.text
.global ht_bijuse
.type ht_bijuse,@function
ht_bijuse:
    mov HT_BIJECTIONS(%rbx),%rdx
    mov HT_NOPS(%rbx),%rcx
    dec %rcx
    add %rcx,%rcx
    call .Llookup
    test %rax,%rax
    jne .Lscheme
    ret
.Lscheme:
    mov HT_TYPES(%rbx),%rdi
    mov %rax,%rsi
    mov %r8,%rdx
    .incbin "build/rawscheme.bin"
.Llookup:
    .incbin "build/bijlookup.bin"
.size ht_bijuse,.-ht_bijuse
.section .note.GNU-stack,"",@progbits
