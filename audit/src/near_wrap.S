/* Compound term wrappers. Pass the six arguments directly to the
   payload routine and call the slot writer with the same stack.
   The two return addresses share the slot below those six words. */
#include "layout.h"
.macro field offset
    mov \offset(%rbx),%rax
    push %rax
.endm
.text
.global HT_SYMBOL
.type HT_SYMBOL,@function
HT_SYMBOL:
    mov HT_NTMS(%rbx),%r9
    cmp HT_TM_LIMIT(%rbx),%r9
    jae .Lfull
    field HT_TERM_HEADS
    field HT_TERM_CAP
    field HT_NM
    field HT_TERMS
    field HT_TYPES
    field HT_TMS
    mov HT_CLASSES(%rbx),%rdx
    mov HT_NTYS(%rbx),%rcx
    mov HT_TYS(%rbx),%r8
    call .Lpayload
    mov HT_TMS(%rbx),%rdi
    mov HT_NTMS(%rbx),%rsi
    mov HT_TM_LIMIT(%rbx),%rcx
    mov HT_NM(%rbx),%r8
    call .Lemit
    add $48,%rsp
    test %rax,%rax
    je .Lexit
    mov %rax,HT_NM(%rbx)
    mov HT_NTMS(%rbx),%rdx
    inc %rdx
    mov %rdx,HT_NTMS(%rbx)
.Lexit:
    ret
.Lfull:
    xor %eax,%eax
    ret
.Lemit:
    .incbin "build/emitcode.bin"
.Lpayload:
    .incbin HT_PAYLOAD
#if HT_OP == 101
    .org 870,0x90
#elif HT_OP == 102
    .org 835,0x90
#else
#error "expected e or f"
#endif
.size HT_SYMBOL, .-HT_SYMBOL
.section .note.GNU-stack,"",@progbits
