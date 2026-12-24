/* Publish the checked operator and both schemes, newest first.
   HT_OP_LIMIT includes the built-in ind. The companion directory
   has one row per subset, with no entry for ind. */
#include "typed.h"
.text
.global ht_ainsert
.type ht_ainsert,@function
ht_ainsert:
    mov HT_NOPS(%rbx),%r8
    cmp HT_OP_LIMIT(%rbx),%r8
    jb .Lwrite
    xor %eax,%eax
    ret
.Lwrite:
    mov HT_OPS(%rbx),%rdx
    sub $32,%rdx
    mov (%r13),%r9
    mov 8(%r13),%r10
    mov %r9,(%rdx)
    mov %r10,8(%rdx)
    mov %r12,16(%rdx)
    mov %r11,24(%rdx)
    mov HT_BIJECTIONS(%rbx),%rcx
    sub $64,%rcx
    mov 16(%r13),%r9
    mov 24(%r13),%r10
    mov %r9,(%rcx)
    mov %r10,8(%rcx)
    mov %rbp,16(%rcx)
    mov %r15,24(%rcx)
    mov 32(%r13),%r9
    mov 40(%r13),%r10
    mov %r9,32(%rcx)
    mov %r10,40(%rcx)
    mov %r14,48(%rcx)
    mov %rax,56(%rcx)
    mov %rdx,HT_OPS(%rbx)
    inc %r8
    mov %r8,HT_NOPS(%rbx)
    mov %rcx,HT_BIJECTIONS(%rbx)
    addq $96,HT_NEXT_PIN(%rbx)
    subq $2,HT_REMAINING(%rbx)
    movq $2,HT_FRESH(%rbx)
    mov $1,%eax
    ret
.size ht_ainsert, .-ht_ainsert
.section .note.GNU-stack,"",@progbits
