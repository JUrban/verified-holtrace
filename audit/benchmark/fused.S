/* Experimental replacement for the first 273 bytes of the application
   handler. Only the return count in RAX is used at the call site. */
#include "../src/layout.h"
.text
.global ht_fused
ht_fused:
    mov HT_NTMS(%rbx),%r9
    cmp HT_TM_LIMIT(%rbx),%r9
    jae .Lbad
    mov HT_CLASSES(%rbx),%rdx
    mov HT_NTYS(%rbx),%rcx
    mov HT_TYS(%rbx),%r8
#if MODE < 3
    mov HT_TMS(%rbx),%rax
    push %rax
    call .Largs
    add $8,%rsp
    cmp $-1,%rdx
    je .Lbad
#else
    movabs $0x800000000000000,%r9
    call .Loperand
    jc .Lbad
    push %rax
    mov HT_TMS(%rbx),%r8
    mov HT_NTMS(%rbx),%rcx
    call .Loperand
    jc .Lfirst
    push %rax
    mov HT_NTMS(%rbx),%rcx
    call .Loperand
    jc .Lsecond
    test %rsi,%rsi
    jne .Lsecond
    mov %rax,%rcx
    pop %rax
    pop %rdx
#endif
    /* RAX holds the function slot, RCX the argument slot,
       RDX the declared codomain. R11 survives the interner. */
    mov %rdx,%r11
    mov HT_TYPES(%rbx),%rdi
#if MODE == 1
    mov %rax,%rsi
    mov %rcx,%rdx
    mov %r11,%rcx
    call .Lapp
    test %rax,%rax
    je .Lbad
    mov %rax,%rcx
#else
    lea -2(%rax,%rax),%r8d
    mov %ecx,%esi
    shl $31,%rsi
    bts $63,%rsi
    add %rdx,%rsi
    cmp (%rdi,%r8,8),%rsi
    jne .Lbad
    shr $32,%rax
    shr $32,%rcx
    shl $31,%rax
    add %rax,%rcx
    bts $63,%rcx
#endif
    mov HT_TERMS(%rbx),%rdi
    mov HT_NM(%rbx),%rsi
    mov HT_TERM_CAP(%rbx),%rdx
    mov HT_TERM_HEADS(%rbx),%r8
    call .Lnear
    test %rax,%rax
    je .Lbad
    mov HT_TMS(%rbx),%rdi
    mov HT_NTMS(%rbx),%rcx
    mov %rax,%r9
    shl $32,%r9
    or %r11,%r9
    mov %r9,(%rdi,%rcx,8)
    cmp %rsi,%rax
    cmovb %rsi,%rax
    inc %rcx
    mov %rax,HT_NM(%rbx)
    mov %rcx,HT_NTMS(%rbx)
    ret
#if MODE == 3
.Lsecond:
    pop %rax
.Lfirst:
    pop %rax
#endif
.Lbad:
    xor %eax,%eax
    ret
    .org 273,0x90
.Lnear:
    .incbin "build/near.bin"
.Lapp:
    .incbin "build/appcode.bin"
.Largs:
    .incbin "build/fast_args.bin",0,75
.Loperand:
    .incbin "build/operand.bin"
.section .note.GNU-stack,"",@progbits
