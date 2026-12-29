/* Load the named binder ID in RCX, the parent's equation in R11
   and the proposed equation in RAX. */
#include "claims.h"
.text
.global ht_absload
.type ht_absload,@function
ht_absload:
    mov HT_ENDS(%rdi),%r8
    mov HT_CELLS(%rdi),%r9
    mov HT_TMS(%rdi),%r10
    mov HT_LEFT(%rdi),%rcx
    mov HT_RIGHT(%rdi),%r11
    mov HT_NTHMS(%rdi),%rax
    mov (%r10,%rcx,8),%rcx
    shr $32,%rcx
    mov 8(%r8,%r11,8),%r11
    mov 8(%r8,%rax,8),%rax
    mov -8(%r9,%r11,8),%r11
    mov -8(%r9,%rax,8),%rax
    mov (%r10,%r11,8),%r11
    mov (%r10,%rax,8),%rax
    mov HT_TERMS(%rdi),%rdx
.size ht_absload, .-ht_absload
.section .note.GNU-stack,"",@progbits
