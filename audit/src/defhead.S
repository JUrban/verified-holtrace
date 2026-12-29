/* Right after ht_equation. Check the LHS variable and its exact name.
   R8,R9 are the two operand IDs. RDX is the term store, RDI names.
   RSI,RCX give the name bytes and R11B the namespace (v or c).
   On success return R8 = RHS, RCX = declared type, R14 = suffix ID. */
.text
.global ht_defhead
.type ht_defhead,@function
ht_defhead:
    dec %r8
    shl $4,%r8
    mov (%rdx,%r8),%rax
    mov %rax,%r10
    shr $62,%r10
    jne .Lbad
    mov %eax,%ebp
    and $0x7fffffff,%ebp
    shr $31,%rax
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    cmp %r11b,%al
    jne .Lbad
    shr $8,%rax
    mov %rax,%r14
.Lmore:
    test %rcx,%rcx
    je .Lend
    test %rax,%rax
    je .Lbad
    dec %rax
    shl $4,%rax
    mov (%rdi,%rax),%rax
    cmp (%rsi),%al
    jne .Lbad
    shr $8,%rax
    inc %rsi
    dec %rcx
    jmp .Lmore
.Lbad:
    xor %eax,%eax
    ret
.Lend:
    test %rax,%rax
    jne .Lbad
    mov %r9,%r8
    mov %rbp,%rcx
    mov $1,%eax
    ret
.size ht_defhead,.-ht_defhead
.section .note.GNU-stack,"",@progbits
