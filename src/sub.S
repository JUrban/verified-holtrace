/* S and T start with a theorem and continue with zero or more pairs.
   Preserve the opcode, input end and theorem slot across the two calls. */
#include "inst.h"
.text
.global ht_sub
.type ht_sub,@function
ht_sub:
    cmp $83,%rdx
    je .Lhandle
    cmp $84,%rdx
    jne .Lother
.Lhandle:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lreject
    push %rdx
    lea (%rdi,%rsi),%rax
    push %rax
    mov HT_NTHMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    pop %rdi
    cmp $-1,%rdx
    je .Ldrop
    sub %rdx,%rdi
    mov %rdx,%rsi
    mov HT_NTYS(%rbx),%rcx
    cmpq $83,(%rsp)
    cmove HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    mov HT_IDS(%rbx),%r8
    mov HT_ID_CAP(%rbx),%r9
    push %rax
    call .Lsequence
    pop %rcx
    pop %rdx
    /* Both the error sentinel and any incomplete pair have bit 0 set. */
    bt $0,%rax
    jc .Lreject
    mov %rdx,HT_WAIT(%rbx)
    mov %rcx,HT_LEFT(%rbx)
    xor %ecx,%ecx
    mov %rcx,HT_RIGHT(%rbx)
    mov %rax,HT_NIDS(%rbx)
    mov $1,%eax
    ret
.Ldrop:
    pop %rdx
.Lreject:
    xor %eax,%eax
    ret
.Lsequence:
    .incbin "build/rawsequence.bin",0,101
.Lslot:
    .incbin "build/slotcode.bin"
.Lother:
.size ht_sub, .-ht_sub
.section .note.GNU-stack,"",@progbits
