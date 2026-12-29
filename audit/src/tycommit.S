/* Publish the final ID in RAX, once per b record. Hidden interning
   never enters this path. Zero or no space returns zero, no write. */
#include "layout.h"
.text
.global ht_tycommit
.type ht_tycommit,@function
ht_tycommit:
    test %rax,%rax
    je .Lexit
    mov HT_NTYS(%rbx),%rcx
    cmp HT_TY_LIMIT(%rbx),%rcx
    jae .Lfull
    mov HT_TYS(%rbx),%rdx
    mov %rax,(%rdx,%rcx,8)
    inc %rcx
    mov %rcx,HT_NTYS(%rbx)
.Lexit:
    ret
.Lfull:
    xor %eax,%eax
    ret
.size ht_tycommit, .-ht_tycommit
.section .note.GNU-stack,"",@progbits
