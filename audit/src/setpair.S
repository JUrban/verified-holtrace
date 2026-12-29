/* Keep the claim pointers from ht_unique. Parent endpoints are their
   conclusions. Only Z deletes the opposite projected conclusion. */
#include "claims.h"
.text
.global ht_setpair
.type ht_setpair,@function
ht_setpair:
    mov HT_ENDS(%rdi),%rax
    mov HT_CELLS(%rdi),%rbp
    mov HT_LEFT(%rdi),%r14
    mov HT_RIGHT(%rdi),%r15
    cmpq $90,HT_WAIT(%rdi)
    mov (%rax,%r14,8),%rdi
    mov 8(%rax,%r14,8),%rcx
    mov (%rax,%r15,8),%rsi
    mov 8(%rax,%r15,8),%r8
    lea (%rbp,%rdi,8),%rdi
    lea -8(%rbp,%rcx,8),%rcx
    lea (%rbp,%rsi,8),%rsi
    lea -8(%rbp,%r8,8),%r8
    je .Ldelete
    mov $-2,%r14
    mov %r14,%r15
    jmp .Lready
.Ldelete:
    mov (%r8),%r14
    mov (%rcx),%r15
    mov 4(%r10,%r14,8),%r14d
    mov 4(%r10,%r15,8),%r15d
    mov (%r11,%r14,4),%r14d
    mov (%r11,%r15,4),%r15d
.Lready:
    movq %r14,%xmm0
.size ht_setpair, .-ht_setpair
.section .note.GNU-stack,"",@progbits
