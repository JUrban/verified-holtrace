/* One question about a pair of archived cells. A nonzero RBP
   exchanges source and target for the reverse inclusion check.
   Preserve both scan cursors, bounds, restart address and direction. */
#include "claims.h"
#include "project.h"
.text
.global ht_scompare
.type ht_scompare,@function
ht_scompare:
    push %r9
    push %r10
    push %r11
    push %r14
    push %r15
    push %rbp
    mov (%r9),%rax
    mov (%r10),%r10
    mov %rax,%r9
    test %rbp,%rbp
    je .Lordered
    mov %r10,%r9
    mov %rax,%r10
.Lordered:
    mov HT_TMS(%rbx),%r11
    mov HT_CLAIMS_SIZE+LP_CACHE(%rbx),%rax
    mov 4(%r11,%r9,8),%r9d
    mov 4(%r11,%r10,8),%r10d
    mov (%rax,%r9,4),%r9d
    mov (%rax,%r10,4),%r10d
    call .Lmatch
    pop %rbp
    pop %r15
    pop %r14
    pop %r11
    pop %r10
    pop %r9
    ret
.Lmatch:
    .incbin "build/rawsmatch.bin"
.size ht_scompare, .-ht_scompare
.section .note.GNU-stack,"",@progbits
