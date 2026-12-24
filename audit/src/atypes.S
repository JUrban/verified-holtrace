/* After acheck, save the parameter spine while building the stamp.
   The last directory entry is ind. Its stamp is always Bool. */
#include "typed.h"
.text
.global ht_atypes
.type ht_atypes,@function
ht_atypes:
    mov HT_NOPS(%rbx),%rdx
    shl $5,%rdx
    add HT_OPS(%rbx),%rdx
    mov -8(%rdx),%r15
    push %r11
    mov %rax,%r11
    mov %r15,%rax
    call .Lstamp
    pop %r11
    test %rax,%rax
    jne .Lschemes
    ret
.Lschemes:
    mov HT_TYS(%rbx),%rdx
    mov (%rdx,%r14,8),%r15
    mov HT_TYPE_MARKER(%rbx),%r14
    .incbin "build/ascheme.bin"
.Lstamp:
    .incbin "build/tystamp.bin"
.size ht_atypes, .-ht_atypes
.section .note.GNU-stack,"",@progbits
