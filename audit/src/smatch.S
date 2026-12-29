/* Compare one projected term after simultaneous term substitution
   with a projected candidate. RDI, RSI are the projected records and
   masks. RDX points at RCX pairs of source and replacement IDs, each
   a 64-bit word. R8D is the OR of the source masks. R9 and R10 carry
   the two roots. A mismatch or resource limit returns zero. */
.text
.global ht_smatch
.type ht_smatch,@function
ht_smatch:
    lea -3145728(%rsp),%r15
    xor %r14d,%r14d
    mov $16777216,%ebp
.Lnode:
    test %rbp,%rbp
    je .Lbad
    dec %rbp
    test %r8d,(%rsi,%r9,4)
    je .Lsame
    mov %r9,%rax
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%r11
    mov %r11,%rax
    shr $62,%rax
    test %rax,%rax
    je .Lleaf
    mov %rax,%r9
    dec %r10
    shl $4,%r10
    mov (%rdi,%r10),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp %r9,%r10
    jne .Lbad
    cmp $2,%r9
    mov %r11,%r9
    mov %rax,%r10
    je .Lpair
    shr $31,%r11
    shr $31,%rax
    cmp %r11,%rax
    jne .Lbad
.Lbody:
    and $0x7fffffff,%r9d
    and $0x7fffffff,%r10d
    jmp .Lnode
.Lpair:
    cmp $393216,%r14
    jae .Lbad
    shr $31,%r11
    and $0x7fffffff,%r11d
    shr $31,%rax
    and $0x7fffffff,%eax
    shl $31,%r11
    add %rax,%r11
    mov %r11,(%r15,%r14,8)
    inc %r14
    jmp .Lbody
.Lleaf:
    mov %rdx,%rax
    mov %rcx,%r11
.Lnext:
    test %r11,%r11
    je .Lsame
    cmp (%rax),%r9
    je .Lfound
    add $16,%rax
    dec %r11
    jmp .Lnext
.Lfound:
    mov 8(%rax),%r9
.Lsame:
    cmp %r9,%r10
    jne .Lbad
.Ldone:
    test %r14,%r14
    je .Lok
    dec %r14
    mov (%r15,%r14,8),%r9
    mov %r9,%r10
    shr $31,%r9
    and $0x7fffffff,%r10d
    jmp .Lnode
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.size ht_smatch, .-ht_smatch
.section .note.GNU-stack,"",@progbits
