/* RDI and RSI hold the payload. RBX is the context from ht_drive.
   Each wrapper reads the slot and dictionary bounds from the context,
   calls a checked payload routine and commits counts only on success.
   A failed payload can have written to a pool. Stop on zero RAX. */
#include "layout.h"
.macro field offset
    mov \offset(%rbx),%rax
    push %rax
.endm
.text
.global HT_SYMBOL
.type HT_SYMBOL,@function
HT_SYMBOL:
#if HT_OP == 97 || HT_OP == 98
    field HT_TYS
    field HT_TYPE_HEADS
    field HT_TYPE_CAP
    field HT_NT
    field HT_TYPES
    field HT_TY_LIMIT
    field HT_NTYS
#if HT_OP == 97
    mov HT_NAMES(%rbx),%rdx
    mov HT_NN(%rbx),%rcx
    mov HT_NAME_CAP(%rbx),%r8
    mov HT_NAME_HEADS(%rbx),%r9
#else
    mov HT_CLASSES(%rbx),%rdx
#endif
    call .Lpayload
    add $56,%rsp
    test %rax,%rax
    je .Lexit
#if HT_OP == 97
    mov %r11,HT_NN(%rbx)
#endif
    mov %rdx,HT_NT(%rbx)
    mov HT_NTYS(%rbx),%rdx
    inc %rdx
    mov %rdx,HT_NTYS(%rbx)
#else
#if HT_OP == 99
    sub $8,%rsp
    field HT_TYPES
#elif HT_OP == 100
    field HT_NAME_HEADS
    field HT_NAME_CAP
    field HT_NN
    field HT_NAMES
#elif HT_OP == 101 || HT_OP == 102
    field HT_TM_LIMIT
#else
#error "unsupported opcode"
#endif
    field HT_TERM_HEADS
    field HT_TERM_CAP
    field HT_NM
    field HT_TERMS
#if HT_OP == 99 || HT_OP == 100
    field HT_TM_LIMIT
    field HT_NTMS
#else
    field HT_TYPES
    mov HT_NTMS(%rbx),%r9
#endif
    field HT_TMS
    mov HT_CLASSES(%rbx),%rdx
    mov HT_NTYS(%rbx),%rcx
    mov HT_TYS(%rbx),%r8
    call .Lpayload
#if HT_OP == 99
    add $72,%rsp
#elif HT_OP == 100
    add $88,%rsp
#else
    add $56,%rsp
#endif
    test %rax,%rax
    je .Lexit
#if HT_OP == 100
    mov %r11,HT_NN(%rbx)
#endif
    mov %rax,HT_NM(%rbx)
    mov HT_NTMS(%rbx),%rdx
    inc %rdx
    mov %rdx,HT_NTMS(%rbx)
#endif
.Lexit:
    ret
.Lpayload:
    .incbin HT_PAYLOAD
.size HT_SYMBOL, .-HT_SYMBOL
.section .note.GNU-stack,"",@progbits
