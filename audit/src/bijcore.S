/* Check f(g x) on the left and x on the right, with both constants
   at their original schemes. R8 and R9 are the two term IDs. R14 and
   R15 are the outer and inner companion entries. R11 points to the
   one-byte name of the expected variable, a for A and r for D. */
#include "typed.h"
.text
.global ht_bijcore
.type ht_bijcore,@function
ht_bijcore:
    push %r11
    push %r9
    push %r15
    push %r14
    mov %r14,%rsi
    call .Lapp
    test %rax,%rax
    je .Lbad
    mov (%rsp),%rdi
    cmp 24(%rdi),%rcx
    jne .Lbad
    mov 8(%rsp),%rsi
    call .Lapp
    test %rax,%rax
    je .Lbad
    mov 8(%rsp),%rdi
    cmp 24(%rdi),%rcx
    jne .Lbad
    cmp 16(%rsp),%r8
    jne .Lbad
    mov 24(%rsp),%rsi
    add $32,%rsp
    mov HT_TERMS(%rbx),%rdx
    mov HT_NAMES(%rbx),%rdi
    mov $1,%ecx
    mov $118,%r11d
    jmp .Lapp+71
.Lbad:
    add $32,%rsp
    xor %eax,%eax
    ret
.Lapp:
    .incbin "build/bijapp.bin"
.size ht_bijcore,.-ht_bijcore
.section .note.GNU-stack,"",@progbits
