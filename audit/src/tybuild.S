/* RBX points at the live context. RCX holds a validated type key.
   Intern one internal node without consuming a wire type slot.
   RAX is the canonical ID, zero on exhaustion. Preserve RCX and R11. */
#include "layout.h"
.text
.global ht_tybuild
.type ht_tybuild,@function
ht_tybuild:
    mov HT_TYPES(%rbx),%rdi
    mov HT_NT(%rbx),%rsi
    mov HT_TYPE_CAP(%rbx),%rdx
    mov HT_TYPE_HEADS(%rbx),%r8
    call .Lbind
    cmp %rax,%rsi
    cmovb %rax,%rsi
    mov %rsi,HT_NT(%rbx)
    ret
.Lbind:
    .incbin "build/bindcode.bin"
.size ht_tybuild, .-ht_tybuild
.section .note.GNU-stack,"",@progbits
