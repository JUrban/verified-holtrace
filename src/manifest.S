/* Prefix of the flexible definition checker. RDX is the context.
   Check the caller's declaration names for freshness. C records will
   independently match these bytes in order. Never inspect a body here.
   Fall through on success with RDI, RSI and RDX unchanged. */
#include "opaque.h"
.text
.global ht_manifest
.type ht_manifest,@function
ht_manifest:
    mov HT_NEXT_PIN(%rdx),%r8
    mov HT_REMAINING(%rdx),%r9
.Louter:
    test %r9,%r9
    je .Lok
    mov (%r8),%rax
    mov 8(%r8),%rbp
    test %rbp,%rbp
    je .Lbad
    cmp $1,%rbp
    jne .Llater
    movzbq (%rax),%rcx
    cmp $61,%rcx
    je .Lbad
    cmp $64,%rcx
    je .Lbad
.Llater:
    add $48,%r8
    dec %r9
    mov %r8,%r10
    mov %r9,%r11
.Linner:
    test %r11,%r11
    je .Louter
    cmp %rbp,8(%r10)
    jne .Lnext
    mov (%r10),%r14
    mov %rbp,%rcx
.Lname:
    dec %rcx
    movzbq (%rax,%rcx),%r15
    cmp (%r14,%rcx),%r15b
    jne .Lnext
    test %rcx,%rcx
    jne .Lname
.Lbad:
    xor %eax,%eax
    ret
.Lnext:
    add $48,%r10
    dec %r11
    jmp .Linner
.Lok:
.size ht_manifest,.-ht_manifest
.section .note.GNU-stack,"",@progbits
