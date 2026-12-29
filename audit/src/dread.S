/* D's reference is newest-first over type declarations only.
   Pending values 0,1,2 mean no extension, C and A respectively.
   A D claim stores 3 plus its distance in the companion directory. */
#include "typed.h"
.text
.global ht_dread
.type ht_dread,@function
ht_dread:
    mov HT_NOPS(%rbx),%rcx
    dec %rcx
    mov HT_CLASSES(%rbx),%rdx
    call .Lindex
    test %rdx,%rdx
    jne .Lbad
    add $3,%rax
    mov %rax,HT_FRESH(%rbx)
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lindex:
    .incbin "build/indexcode.bin"
.size ht_dread,.-ht_dread
.section .note.GNU-stack,"",@progbits
