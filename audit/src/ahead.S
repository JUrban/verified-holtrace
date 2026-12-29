/* Prefix of an A record. Receive payload and length in RDI and RSI
   with the live context in RBX. On success R14 and RBP are absolute
   type and predicate slots, RSI the proof slot and R15 the remaining
   descriptor length. The descriptor and predicate still need checking. */
#include "claims.h"
.text
.global ht_ahead
.type ht_ahead,@function
ht_ahead:
    mov HT_CLASSES(%rbx),%rdx
    mov HT_NTYS(%rbx),%rcx
    mov HT_NTMS(%rbx),%r8
    mov HT_NTHMS(%rbx),%r9
    call .Ltrio
    cmp $-1,%rdx
    je .Lreject
    mov %rdx,%r15
    mov %r8,%r14
    mov %rax,%rbp
    mov %rcx,%rsi
    mov %rax,%rdx
    mov %rbx,%rdi
.Lwitness:
    .incbin "build/rawwitness.bin"
.Lreject:
    xor %eax,%eax
    ret
.Ltrio:
    .incbin "build/rawtrio.bin"
.size ht_ahead, .-ht_ahead
.section .note.GNU-stack,"",@progbits
