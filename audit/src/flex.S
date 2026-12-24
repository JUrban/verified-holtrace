/* Each entry gets the physical term slot in RAX and the matching
   descriptor field in RSI. A nonzero word count uses the original
   named comparator. Zero requests validation from the trace itself. */
#include "opaque.h"
.text
.global ht_flex
.type ht_flex,@function
ht_flex:
.Lbase:
    jmp .Lintro
.Lclaim:
    cmpq $0,8(%rsi)
    jne .Lbase-2497+740
    mov $99,%r11d
    sub $32,%rsi
    mov 8(%rsi),%rcx
    mov (%rsi),%rsi
    mov HT_TMS(%rbx),%rdx
    mov (%rdx,%rax,8),%rax
    mov HT_TERMS(%rbx),%rdx
    mov HT_NAMES(%rbx),%rdi
    call .Lequation
    test %rax,%rax
    je .Lbad
    jmp .Llookup
.Lintro:
    cmpq $0,8(%rsi)
    jne .Lbase-2497+740
    mov $118,%r11d
    sub $16,%rsi
    mov 8(%rsi),%rcx
    mov (%rsi),%rsi
    mov HT_TMS(%rbx),%rdx
    mov (%rdx,%rax,8),%rax
    mov HT_TERMS(%rbx),%rdx
    mov HT_NAMES(%rbx),%rdi
    call .Lequation
    test %rax,%rax
    je .Lbad
    mov HT_TYPES(%rbx),%rdi
    mov HT_TERMS(%rbx),%rsi
    mov HT_NAMES(%rbx),%rdx
    jmp .Lequation+231
.Lbad:
    xor %eax,%eax
    ret

/* Reopen the original C equation. Both the exact suffix and the RHS
   must agree with the new theorem. A table hit alone proves neither. */
.Llookup:
    mov HT_SYMBOLS(%rbx),%rdx
    mov (%rdx,%r14,8),%rax
    test %rax,%rax
    je .Lbad
    mov HT_TMS(%rbx),%rdx
    mov -8(%rdx,%rax,8),%rax
    shr $32,%rax
    mov HT_TERMS(%rbx),%rdi
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    mov %eax,%ecx
    and $0x7fffffff,%ecx
    cmp %r8,%rcx
    jne .Lbad
    shr $31,%rax
    and $0x7fffffff,%eax
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    and $0x7fffffff,%eax
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    shr $31,%rax
    mov HT_NAMES(%rbx),%rdi
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    shr $8,%rax
    cmp %r14,%rax
    jne .Lbad
    mov $1,%eax
    ret
.Lequation:
.size ht_flex,.-ht_flex
.section .note.GNU-stack,"",@progbits
