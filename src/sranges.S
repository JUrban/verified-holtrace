/* S passes its mask in R8. T moves the type dictionary into R8.
   Fetch the parent and candidate using absolute theorem slots. */
#include "inst.h"
.text
.global ht_sranges
.type ht_sranges,@function
ht_sranges:
#ifdef HT_TYPE
    mov %rdi,%r8
#endif
    mov HT_ENDS(%rbx),%rdi
    mov HT_CELLS(%rbx),%rsi
    mov HT_LEFT(%rbx),%rax
    mov (%rdi,%rax,8),%r9
    mov 8(%rdi,%rax,8),%r11
    mov HT_NTHMS(%rbx),%rax
    mov (%rdi,%rax,8),%r10
    mov 8(%rdi,%rax,8),%r14
    lea (%rsi,%r9,8),%r9
    lea (%rsi,%r10,8),%r10
    lea -8(%rsi,%r11,8),%r11
    lea -8(%rsi,%r14,8),%r14
    mov HT_CLAIMS_SIZE+LP_RECORDS(%rbx),%rdi
#ifdef HT_TYPE
    mov HT_TERMS(%rbx),%rsi
#else
    mov HT_CLAIMS_SIZE+LP_MASKS(%rbx),%rsi
#endif
.size ht_sranges, .-ht_sranges
.section .note.GNU-stack,"",@progbits
