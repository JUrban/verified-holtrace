/* After setopen and unique, also check the claimed conclusion type.
   The decoder has established an even number of slot words. */
#include "inst.h"
.text
.global ht_sopen
.type ht_sopen,@function
ht_sopen:
    mov (%r9),%rax
    mov (%r10,%rax,8),%rax
    mov %eax,%eax
    dec %rax
    shl $4,%rax
    mov HT_TYPES(%rdi),%r8
    cmpq $0,(%r8,%rax)
    je .Lok
    xor %eax,%eax
    ret
.Lok:
    mov HT_IDS(%rdi),%rdx
    mov HT_NIDS(%rdi),%rcx
    shr %rcx
#ifdef HT_TYPE
    mov HT_TYS(%rdi),%rsi
    mov %r8,%rdi
#else
    mov %r11,%r9
    mov %r10,%rsi
    mov HT_TERMS(%rdi),%rdi
#endif
.size ht_sopen, .-ht_sopen
.section .note.GNU-stack,"",@progbits
