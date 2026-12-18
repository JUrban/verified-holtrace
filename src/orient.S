/* EQ_MP requires a Boolean result. Destruct the left parent's equation
   and compare its sides to the right parent and claimed conclusion. */
#include "claims.h"
.text
.global ht_orient
.type ht_orient,@function
ht_orient:
    mov %eax,%r8d
    dec %r8
    shl $4,%r8
    mov HT_TYPES(%rdi),%r9
    cmpq $0,(%r9,%r8)
    je .Lok
    xor %eax,%eax
    ret
.Lok:
    mov %rax,%r8
    mov %r11,%rax
    mov %rcx,%r11
    mov %r8,%rcx
.size ht_orient, .-ht_orient
.section .note.GNU-stack,"",@progbits
