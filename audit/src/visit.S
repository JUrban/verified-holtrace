/* Check VFREE_IN on the parent hypotheses of ABS. RDX is the named
   table, R11 the variable, R10 the term slots. RSI..RCX denotes the
   cell range. R15 points at a private 48 KiB work stack. RSP never
   moves. The scan rejects on either resource limit. */
.text
.global ht_visit
.type ht_visit,@function
ht_visit:
    lea -3145728(%rsp),%r15
    xor %r14d,%r14d
    mov $16777216,%ebp
.Louter:
    cmp %rsi,%rcx
    je .Lok
    mov (%rsi),%rax
    mov (%r10,%rax,8),%rax
    shr $32,%rax
    add $8,%rsi
.Lnode:
    test %rbp,%rbp
    je .Lreject
    dec %rbp
    cmp %r11,%rax
    je .Lreject
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r8
    shr $62,%r8
    cmp $2,%r8
    jb .Ldone
    mov %rax,%r9
    shr $31,%r9
    and $0x7fffffff,%r9d
    and $0x7fffffff,%eax
    cmp $2,%r8
    je .Lpair
    cmp %r11,%r9
    je .Ldone
    jmp .Lnode
.Lpair:
    cmp $393216,%r14
    jae .Lreject
    mov %r9,(%r15,%r14,8)
    inc %r14
    jmp .Lnode
.Ldone:
    test %r14,%r14
    je .Louter
    dec %r14
    mov (%r15,%r14,8),%rax
    jmp .Lnode
.Lreject:
    xor %eax,%eax
    ret
.Lok:
.size ht_visit, .-ht_visit
.section .note.GNU-stack,"",@progbits
