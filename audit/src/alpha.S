/* Compare two valid named IDs. Result 1 means equal modulo alpha,
   2 means different, and 0 means the projection failed. */
#include "project.h"
.text
.global ht_alpha
.type ht_alpha,@function
ht_alpha:
    cmp %rdx,%rsi
    je .Lequal
    mov %rdx,%rcx
    cmovb %rsi,%rcx
    cmovb %rdx,%rsi
    push %rcx
    call .Lproject
    pop %rcx
    test %rax,%rax
    je .Lreturn
    mov LP_CACHE(%rdi),%rdx
    cmp (%rdx,%rcx,4),%eax
    jne .Ldifferent
.Lequal:
    mov $1,%eax
.Lreturn:
    ret
.Ldifferent:
    mov $2,%eax
    ret
.Lproject:
    .incbin "build/rawproject.bin"
.size ht_alpha, .-ht_alpha
.section .note.GNU-stack,"",@progbits
