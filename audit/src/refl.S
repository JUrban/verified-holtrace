/* Check REFL modulo alpha using a fully populated projection cache. */
#include "claims.h"
#include "project.h"
.text
.global ht_refl
.type ht_refl,@function
ht_refl:
    cmpq $82,HT_WAIT(%rdi)
    jne .Lmore
    mov HT_ENDS(%rdi),%rdx
    mov HT_NTHMS(%rdi),%rcx
    mov (%rdx,%rcx,8),%r8
    lea 1(%r8),%rax
    cmp %rax,8(%rdx,%rcx,8)
    jne .Lno
    mov HT_CELLS(%rdi),%r9
    mov HT_TMS(%rdi),%rdx
    mov HT_LEFT(%rdi),%rcx
    mov (%rdx,%rcx,8),%r11
    shr $32,%r11
    mov (%r9,%r8,8),%rcx
    mov (%rdx,%rcx,8),%rax
    mov HT_TERMS(%rdi),%rdx
    .incbin "build/rawequation.bin"
    mov HT_CLAIMS_SIZE+LP_CACHE(%rdi),%rdx
    mov (%rdx,%r11,4),%eax
    cmp (%rdx,%r8,4),%eax
    jne .Lno
    cmp (%rdx,%r9,4),%eax
    jne .Lno
    mov $1,%eax
    ret
.Lno:
    xor %eax,%eax
    ret
.Lmore:
.size ht_refl, .-ht_refl
.section .note.GNU-stack,"",@progbits
