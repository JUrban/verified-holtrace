/* Duplicate the one parent interval for the verified union walk. */
#include "claims.h"
.text
.global ht_setone
.type ht_setone,@function
ht_setone:
    mov HT_ENDS(%rdi),%rax
    mov HT_CELLS(%rdi),%rbp
    mov HT_RIGHT(%rdi),%r15
    mov (%rax,%r15,8),%rsi
    mov 8(%rax,%r15,8),%r8
    lea (%rbp,%rsi,8),%rsi
    lea -8(%rbp,%r8,8),%r8
    mov %rsi,%rdi
    mov %r8,%rcx
    mov $-2,%r15
    movq %r15,%xmm0
.size ht_setone, .-ht_setone
.section .note.GNU-stack,"",@progbits
