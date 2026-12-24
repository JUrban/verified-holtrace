/* A pending subset claim has exactly one term slot in RAX. Its
   direction and row come from the earlier A or D transition. */
#include "typed.h"
.text
.global ht_bijselect
.type ht_bijselect,@function
ht_bijselect:
    mov HT_TMS(%rbx),%rsi
    mov (%rsi,%rax,8),%rax
    mov HT_BIJECTIONS(%rbx),%r14
    mov HT_FRESH(%rbx),%rcx
    sub $2,%rcx
    je .Lclaim
    dec %rcx
    shl $6,%rcx
    add %rcx,%r14
    mov $1,%ecx
.Lclaim:
    .incbin "build/bijclaim.bin"
.size ht_bijselect,.-ht_bijselect
.section .note.GNU-stack,"",@progbits
