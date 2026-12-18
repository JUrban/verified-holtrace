/* Close a projected node over a named variable. Registers at entry
   are RDI pool, RSI projection ID, RDX variable ID, RCX depth, R8
   remaining stack frames. The pool pointer survives all calls. */
#include "project.h"
.text
.global ht_close_code
.type ht_close_code,@function
ht_close_code:
.Lclose:
    mov LP_MASKS(%rdi),%rax
    mov (%rax,%rsi,4),%eax
    bt %edx,%eax
    jnc .Lsame
    test %r8,%r8
    jz .Lno
    cmpq $0,LP_FUEL(%rdi)
    je .Lno
    decq LP_FUEL(%rdi)
    mov %rsi,%rax
    dec %rax
    shl $4,%rax
    mov LP_RECORDS(%rdi),%r9
    mov (%r9,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jae .Lcompound
    shl $31,%rdx
    cmp %rdx,%rax
    jne .Lsame
    /* The only matching atom is the free variable. */
    mov %rcx,%rsi
    xor %edx,%edx
    jmp .Lintern
.Lsame:
    mov %rsi,%rax
    ret
.Lno:
    xor %eax,%eax
    ret
.Lcompound:
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    mov %rdx,%r12
    mov %rcx,%r13
    dec %r8
    mov %r8,%r14
    mov %eax,%r15d
    and $0x7fffffff,%r15d
    shr $31,%rax
    cmp $3,%r10
    je .Llam
    /* First close the operator. Save its new ID. */
    mov %eax,%esi
    and $0x7fffffff,%esi
    call .Lclose
    test %rax,%rax
    je .Lpop
    mov %rax,%rbx
    bts $32,%rbx
    jmp .Lchild
.Llam:
    mov %rax,%rbx
    inc %r13
.Lchild:
    mov %r15,%rsi
    mov %r12,%rdx
    mov %r13,%rcx
    mov %r14,%r8
    call .Lclose
    test %rax,%rax
    je .Lpop
    mov LP_MASKS(%rdi),%r8
    mov (%r8,%rax,4),%edx
    bt $31,%rbx
    jc .Lkey
    mov %ebx,%ecx
    or (%r8,%rcx,4),%edx
.Lkey:
    shl $31,%rbx
    lea (%rbx,%rax),%rsi
    call .Lintern
.Lpop:
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    ret
.Lintern:
    .incbin "build/rawlintern.bin"
.size ht_close_code, .-ht_close_code
.section .note.GNU-stack,"",@progbits
