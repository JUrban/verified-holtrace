/* Start the read-only tail for E, P, V and Z. */
#include "claims.h"
#include "project.h"
.text
.global ht_setopen
.type ht_setopen,@function
ht_setopen:
    mov HT_ENDS(%rdi),%rax
    mov HT_NTHMS(%rdi),%rcx
    mov HT_CELLS(%rdi),%r8
    mov (%rax,%rcx,8),%rdx
    mov 8(%rax,%rcx,8),%r9
    lea (%r8,%rdx,8),%rdx
    lea -8(%r8,%r9,8),%r9
    mov HT_TMS(%rdi),%r10
    mov HT_CLAIMS_SIZE+LP_CACHE(%rdi),%r11
    mov %rdx,%rsi
.size ht_setopen, .-ht_setopen
.section .note.GNU-stack,"",@progbits
