/* Fill the projection cache through the last named record. Empty
   dictionaries and resource failures return zero before publication. */
#include "claims.h"
.text
.global ht_precache
.type ht_precache,@function
ht_precache:
    mov HT_NM(%rdi),%rsi
    test %rsi,%rsi
    jne .Lwork
.Lno:
    xor %eax,%eax
    ret
.Lwork:
    add $HT_CLAIMS_SIZE,%rdi
    call .Lproject
    test %rax,%rax
    je .Lno
    sub $HT_CLAIMS_SIZE,%rdi
    mov $1,%esi
    jmp .Lvalidate
.Lproject:
    .incbin "build/rawproject.bin"
.Lvalidate:
.size ht_precache, .-ht_precache
.section .note.GNU-stack,"",@progbits
