/* Placed after ht_dispatch. Queue one- and two-operand instructions in
   physical slot order. Other opcodes continue with the following code.
   A claim must still verify and consume the queued rule. */
#include "rules.h"
.text
.global ht_fixed
.type ht_fixed,@function
ht_fixed:
    cmp $86,%rdx
    je .Ltwo
    cmp $69,%rdx
    je .Ltwo
    cmp $82,%rdx
    je .Lone
    cmp $66,%rdx
    je .Lone
    cmp $85,%rdx
    je .Lone
    cmp $80,%rdx
    je .Ltwo
    cmp $90,%rdx
    je .Ltwo
    cmp $70,%rdx
    je .Ltwo
    jmp .Lother
.Lone:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lreject
    push %rdx
    mov HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lslot
    xor %ecx,%ecx
    jmp .Lcommit
.Ltwo:
    cmpq $0,HT_WAIT(%rbx)
    jne .Lreject
    push %rdx
    mov HT_NTHMS(%rbx),%r8
    mov %r8,%rcx
    cmp $70,%rdx
    cmove HT_NTMS(%rbx),%rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lduo
.Lcommit:
    pop %r8
    test %rdx,%rdx
    jne .Lreject
    mov %r8,HT_WAIT(%rbx)
    mov %rax,HT_LEFT(%rbx)
    mov %rcx,HT_RIGHT(%rbx)
    mov $1,%eax
    ret
.Lreject:
    xor %eax,%eax
    ret
.Lduo:
    .incbin "build/duocode.bin",0,43
.Lslot:
    .incbin "build/slotcode.bin"
.Lother:
.size ht_fixed, .-ht_fixed
.section .note.GNU-stack,"",@progbits
