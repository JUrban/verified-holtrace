/* Load typed slots for the two parent conclusions (R11, RCX) and
   the proposed conclusion (RAX). RDX terms, RSI projection cache. */
#include "claims.h"
#include "project.h"
.text
.global ht_triple
.type ht_triple,@function
ht_triple:
    mov HT_ENDS(%rdi),%r8
    mov HT_CELLS(%rdi),%r9
    mov HT_TMS(%rdi),%r10
    mov HT_LEFT(%rdi),%r11
    mov HT_RIGHT(%rdi),%rcx
    mov HT_NTHMS(%rdi),%rax
    mov 8(%r8,%r11,8),%r11
    mov 8(%r8,%rcx,8),%rcx
    mov 8(%r8,%rax,8),%rax
    mov -8(%r9,%r11,8),%r11
    mov -8(%r9,%rcx,8),%rcx
    mov -8(%r9,%rax,8),%rax
    mov (%r10,%r11,8),%r11
    mov (%r10,%rcx,8),%rcx
    mov (%r10,%rax,8),%rax
    mov HT_TERMS(%rdi),%rdx
    mov HT_CLAIMS_SIZE+LP_CACHE(%rdi),%rsi
.size ht_triple, .-ht_triple
.section .note.GNU-stack,"",@progbits
