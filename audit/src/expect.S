/* Match the complete named term against a separate sequence of little-
   endian 16-bit tokens. Each token visits one term, type or name node.
   RDI context, RAX packed term. The EOF caller already checked that
   there is exactly one term in the theorem and no hypotheses. */
#include "layout.h"
.text
.global ht_expect
.type ht_expect,@function
ht_expect:
    shr $32,%rax
    mov $HT_TERMS,%edx
    mov 352(%rdi),%rsi
    mov 360(%rdi),%r11
    xor %r14d,%r14d
    lea -3145728(%rsp),%r15
.Lvisit:
    test %r11,%r11
    je .Lreject
    movzwl (%rsi),%r10d
    add $2,%rsi
    dec %r11
    mov (%rdi,%rdx),%r8
    dec %rax
    shl $4,%rax
    mov (%r8,%rax),%rcx
    test %rdx,%rdx
    je .Lname
    mov %ecx,%r9d
    and $0x7fffffff,%r9d
    mov %rcx,%rax
    shr $31,%rax
    and $0x7fffffff,%eax
    shr $62,%rcx
    cmp $HT_TYPES,%edx
    je .Ltype
    test %ecx,%ecx
    je .Lvar
    cmp $1,%ecx
    je .Lprimitive
    add $512,%ecx
    mov $HT_TERMS,%r8d
    jmp .Lpair
.Lvar:
    mov $512,%ecx
    xor %edx,%edx
    mov $HT_TYPES,%r8d
    jmp .Lpair
.Lprimitive:
    /* Equality is 513 and choice is 520. */
    imul $7,%eax,%ecx
    add $513,%ecx
    mov $HT_TYPES,%edx
    mov %r9,%rax
    jmp .Lone
.Ltype:
    test %ecx,%ecx
    je .Lbase
    cmp $1,%ecx
    je .Ltyvar
    mov $518,%ecx
    mov $HT_TYPES,%r8d
.Lpair:
    cmp %ecx,%r10d
    jne .Lreject
    cmp $393216,%r14
    jae .Lreject
    /* Save a pair of 32-bit words. Bits 32..63 are the canonical ID. */
    shl $32,%r9
    or %r8,%r9
    mov %r9,(%r15,%r14,8)
    inc %r14
    jmp .Lvisit
.Ltyvar:
    mov $517,%ecx
    xor %edx,%edx
.Lone:
    cmp %ecx,%r10d
    jne .Lreject
    jmp .Lvisit
.Lbase:
    /* Bool is 516, individuals 519. */
    lea 516(%r9,%r9,2),%ecx
    jmp .Lleaf
.Lname:
    mov %rcx,%rax
    shr $8,%rax
    movzbl %cl,%ecx
    test %rax,%rax
    jne .Lone
    add $256,%ecx
.Lleaf:
    cmp %ecx,%r10d
    jne .Lreject
    test %r14,%r14
    je .Lfinish
    dec %r14
    mov (%r15,%r14,8),%rax
    mov %eax,%edx
    shr $32,%rax
    jmp .Lvisit
.Lfinish:
    test %r11,%r11
    jne .Lreject
    mov $1,%eax
    ret
.Lreject:
    xor %eax,%eax
    ret
    .fill 316-(.-ht_expect),1,0x90
.size ht_expect, .-ht_expect
.section .note.GNU-stack,"",@progbits
