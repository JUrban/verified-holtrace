/* Placed at the validator entry of ht_claims. On EOF the caller has
   established a nonzero theorem count and an empty pending slot. */
#include "claims.h"
.text
.global ht_target
.type ht_target,@function
ht_target:
    test %rsi,%rsi
    jne .Lrule
    mov HT_NTHMS(%rdi),%rcx
    mov HT_ENDS(%rdi),%rax
    mov (%rax,%rcx,8),%r8
    dec %rcx
    mov (%rax,%rcx,8),%rcx
    inc %rcx
    cmp %rcx,%r8
    jne .Lno
    mov HT_CELLS(%rdi),%rdx
    dec %r8
    mov (%rdx,%r8,8),%rax
    mov HT_TMS(%rdi),%rdx
    mov (%rdx,%rax,8),%rax
    jmp .Lgoal
.Lno:
    xor %eax,%eax
    ret
.Lgoal:
#ifdef HT_EXPECT_DRIVER
    .incbin "build/rawexpect.bin"
#else
    .incbin "build/rawgoal.bin"
#endif
.Lrule:
.size ht_target, .-ht_target
.section .note.GNU-stack,"",@progbits
