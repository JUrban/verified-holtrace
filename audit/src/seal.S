/* Check the side conditions for the RHS of a definition.
   RDI types, RSI terms, RDX names, RCX scheme ID, R8 RHS ID.
   The caller has already checked typing and scope. RBP, R14, R15 are
   private temporaries as in ht_scheme. Never write into the graphs.

   R14 counts pending tasks in the lower half of the 48 KiB workspace.
   RCX counts collected type variables in the upper half. Task words
   hold an ID below bit 31 and a kind in bits 32..33.
   0 inspect term, 1 cover type, 2 gather type, 3 leave binder. */
.text
.global ht_seal
.type ht_seal,@function
ht_seal:
    lea -3145728(%rsp),%r15
    mov %r8,(%r15)
    mov $1,%r14d
    mov %rcx,%r8
    xor %ecx,%ecx
    mov $2,%r9d
    mov $16777216,%ebp
.Lvisit:
    test %rbp,%rbp
    je .Lbad
    dec %rbp
    cmp $3,%r9
    je .Lpop
    mov %r8,%rax
    dec %rax
    shl $4,%rax
    test %r9,%r9
    je .Lterm
    mov (%rdi,%rax),%r10
    mov %r10,%rax
    shr $62,%rax
    test %rax,%rax
    je .Lpop
    cmp $1,%rax
    jne .Lpair
    mov $1,%eax
    shl $32,%rax
    add %r8,%rax
    cmp $2,%r9
    jne .Lcover
    cmp $196608,%rcx
    jae .Lbad
    mov %rax,1572864(%r15,%rcx,8)
    inc %rcx
    jmp .Lpop
.Lcover:
    mov %rcx,%r11
.Ltype_loop:
    test %r11,%r11
    je .Lbad
    dec %r11
    cmp %rax,1572864(%r15,%r11,8)
    jne .Ltype_loop
    jmp .Lpop
.Lterm:
    mov (%rsi,%rax),%r10
    mov %r10,%rax
    shr $62,%rax
    cmp $2,%rax
    je .Lpair
    ja .Lscope
    test %rax,%rax
    jne .Lleaf
    mov %r10,%rax
    shr $31,%rax
    dec %rax
    shl $4,%rax
    cmpb $118,(%rdx,%rax)
    jne .Lleaf
    mov $3,%eax
    shl $32,%rax
    add %r8,%rax
    mov %r14,%r11
.Lvar_loop:
    test %r11,%r11
    je .Lbad
    dec %r11
    cmp %rax,(%r15,%r11,8)
    jne .Lvar_loop
.Lleaf:
    mov $1,%r9d
    jmp .Lright
.Lscope:
    /* Visit the binder itself for type coverage, then the body.
       Only the matching marker permits an occurrence of a user var. */
    cmp $196607,%r14
    jae .Lbad
    mov %r10,%r8
    shr $31,%r8
    and $0x7fffffff,%r8d
    mov $3,%eax
    shl $32,%rax
    add %r8,%rax
    mov %rax,(%r15,%r14,8)
    inc %r14
    and $0x7fffffff,%r10d
    mov %r10,(%r15,%r14,8)
    inc %r14
    jmp .Lvisit
.Lpair:
    cmp $196608,%r14
    jae .Lbad
    mov %r10,%rax
    shr $31,%rax
    and $0x7fffffff,%eax
    mov %r9,%r11
    shl $32,%r11
    add %r11,%rax
    mov %rax,(%r15,%r14,8)
    inc %r14
.Lright:
    mov %r10,%r8
    and $0x7fffffff,%r8d
    jmp .Lvisit
.Lpop:
    test %r14,%r14
    je .Lok
    dec %r14
    mov (%r15,%r14,8),%r9
    mov %r9d,%r8d
    shr $32,%r9
    jmp .Lvisit
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.size ht_seal,.-ht_seal
.section .note.GNU-stack,"",@progbits
