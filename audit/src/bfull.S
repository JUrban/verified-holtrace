/* Extended b payload. Decode the two built-ins first. Neither the old
   raw Ind marker nor the all-ones sentinel can enter a wire slot. */
#include "layout.h"
.text
.global ht_bfull
.type ht_bfull,@function
ht_bfull:
    mov %rdi,%rbp
    mov %rsi,%r14
    mov HT_CLASSES(%rbx),%rdx
    mov HT_NTYS(%rbx),%rcx
    mov HT_TYS(%rbx),%r8
    call .Lprim
    cmp $-1,%rax
    je .Lother
    cmp $1,%rax
    je .Lother
    mov %rax,%rcx
    call .Lbuild
    jmp .Lcommit
.Lother:
    mov %rbp,%rdi
    mov %r14,%rsi
.Lextend:
    .incbin "build/tyextend.bin"
.set .Lcommit, .Lextend+5
.Lbuild:
    .incbin "build/tybuild.bin"
.Lprim:
    .incbin "build/tyconcode.bin"
.size ht_bfull, .-ht_bfull
.section .note.GNU-stack,"",@progbits
