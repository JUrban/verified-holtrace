/* MK_COMB. Both sides of the claimed equation must be applications.
   Compare each operator and argument to the appropriate parent side. */
.text
.global ht_mkcomb
.type ht_mkcomb,@function
ht_mkcomb:
.macro check_app app,fn,arg
    mov \app,%rax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%ecx
    and $0x7fffffff,%ecx
    shr $31,%rax
    and $0x7fffffff,%eax
    mov (%rsi,\fn,4),%r10d
    cmp (%rsi,%rax,4),%r10d
    jne .Lno
    mov (%rsi,\arg,4),%r10d
    cmp (%rsi,%rcx,4),%r10d
    jne .Lno
.endm
    check_app %r14,%rbp,%r8
    check_app %r15,%r11,%r9
    jmp .Lok
.Lno:
    xor %eax,%eax
    ret
.Lok:
.size ht_mkcomb, .-ht_mkcomb
.section .note.GNU-stack,"",@progbits
