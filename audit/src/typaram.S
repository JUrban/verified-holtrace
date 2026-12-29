/* Decode exactly R15 type operands after the arity. Copy their canonical
   IDs to the scratch array at RBP in wire order. R14 is the input end.
   RBX points at declarations. On success RDI/RSI identify the name. */
#include "layout.h"
.text
.global ht_typaram
.type ht_typaram,@function
ht_typaram:
.Lnext:
    test %r15,%r15
    je .Lok
    mov HT_CLASSES(%rbx),%rdx
    mov HT_NTYS(%rbx),%rcx
    call .Lslot
    cmp $-1,%rdx
    je .Lbad
    mov HT_TYS(%rbx),%rcx
    mov (%rcx,%rax,8),%rax
    mov %rax,(%rbp)
    add $8,%rbp
    mov %rdx,%rsi
    mov %r14,%rdi
    sub %rsi,%rdi
    dec %r15
    jmp .Lnext
.Lok:
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lslot:
    .incbin "build/slotcode.bin"
.size ht_typaram, .-ht_typaram
.section .note.GNU-stack,"",@progbits
