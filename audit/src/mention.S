/* Does the predicate actually mention this type variable? RDI types,
   RSI terms, RDX canonical Tyvar ID, R8 predicate ID. The other
   direction of coverage and the binder checks are handled by ht_seal.
   Work items are (term or type, ID) in the same format as ht_seal. */
.text
.global ht_mention
.type ht_mention,@function
ht_mention:
    lea -3145728(%rsp),%r15
    xor %r14d,%r14d
    xor %r9d,%r9d
    mov $16777216,%ebp
.Lvisit:
    test %rbp,%rbp
    je .Lbad
    dec %rbp
    mov %r8,%rax
    dec %rax
    shl $4,%rax
    test %r9,%r9
    je .Lterm
    cmp %rdx,%r8
    je .Lok
    mov (%rdi,%rax),%r10
    test %r10,%r10
    js .Lpair
.Lpop:
    test %r14,%r14
    je .Lbad
    dec %r14
    mov (%r15,%r14,8),%r9
    mov %r9d,%r8d
    shr $32,%r9
    jmp .Lvisit
.Lterm:
    mov (%rsi,%rax),%r10
    test %r10,%r10
    js .Lpair
    mov $1,%r9d
    jmp .Lright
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
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.size ht_mention,.-ht_mention
.section .note.GNU-stack,"",@progbits
