/* Type instance check for a declared constant. RDI points to the type
   records, RSI is the declared scheme ID, RDX the requested type ID.
   As in the rule handlers, RBP, R14 and R15 are available as temporaries.
   The 48 KiB scratch holds two disjoint stacks of packed type ID pairs. */
.text
.global ht_scheme
.type ht_scheme,@function
ht_scheme:
    /* Only the two roots can use this shortcut. Equal children can
       still constrain a type variable that occurs elsewhere. */
    cmp %rsi,%rdx
    je .Lok
    lea -3145728(%rsp),%r15
    xor %r14d,%r14d
    xor %ecx,%ecx
    mov $16777216,%ebp
.Lpair:
    sub $1,%rbp
    jb .Lbad
    lea -1(%rsi),%rax
    shl $4,%rax
    mov (%rdi,%rax),%r8
    lea -1(%rdx),%rax
    shl $4,%rax
    mov (%rdi,%rax),%r9
    mov %r8,%rax
    shr $62,%rax
    je .Lground
    /* Key 1 is the raw Ind leaf inside a type constructor. Ground
       markers may match each other. Never bind a variable to one. */
    cmp $1,%r9
    je .Lbad
    dec %rax
    je .Lvariable
    mov %r9,%rax
    shr $62,%rax
    cmp $2,%rax
    jne .Lbad
    cmp $196608,%r14
    jae .Lbad
    /* Save the domains. Check the two codomains first. */
    mov %r8,%rsi
    mov %r9,%rdx
    shr $31,%r8
    shr $31,%r9
    and $0x7fffffff,%r8d
    and $0x7fffffff,%r9d
    shl $31,%r8
    add %r9,%r8
    mov %r8,(%r15,%r14,8)
    inc %r14
    and $0x7fffffff,%esi
    and $0x7fffffff,%edx
    jmp .Lpair
.Lvariable:
    lea -1572864(%rsp),%rax
    mov %rcx,%r11
.Lnext:
    test %r11,%r11
    je .Ladd
    mov (%rax),%r8
    mov %r8,%r9
    shr $31,%r8
    cmp %rsi,%r8
    je .Lbound
    add $8,%rax
    dec %r11
    jmp .Lnext
.Ladd:
    cmp $196608,%rcx
    jae .Lbad
    shl $31,%rsi
    add %rdx,%rsi
    mov %rsi,(%rax)
    inc %rcx
    jmp .Ldone
.Lbound:
    and $0x7fffffff,%r9d
    cmp %rdx,%r9
    jne .Lbad
    jmp .Ldone
.Lground:
    cmp %rsi,%rdx
    jne .Lbad
.Ldone:
    test %r14,%r14
    je .Lok
    dec %r14
    mov (%r15,%r14,8),%rsi
    mov %rsi,%rdx
    shr $31,%rsi
    and $0x7fffffff,%edx
    jmp .Lpair
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.size ht_scheme, .-ht_scheme
.section .note.GNU-stack,"",@progbits
