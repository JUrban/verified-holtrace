/* Validate every S pair, including repeated sources, before comparison.
   RDI is the named record base, RSI the slots, R9 the projection cache.
   RDX points to RCX adjacent pairs, in wire order. On success the same
   array holds projected ID pairs and R8D is the source mask. */
.text
.global ht_sbind
.type ht_sbind,@function
ht_sbind:
    mov %rdx,%r10
    mov %rcx,%r11
    xor %r8d,%r8d
.Lnext:
    test %r11,%r11
    je .Lok
    mov (%r10),%rax
    mov 8(%r10),%r14
    mov (%rsi,%rax,8),%rax
    mov (%rsi,%r14,8),%r14
    cmp %eax,%r14d
    jne .Lbad
    shr $32,%rax
    shr $32,%r14
    mov %rax,%r15
    dec %r15
    shl $4,%r15
    mov (%rdi,%r15),%r15
    shr $62,%r15
    test %r15,%r15
    jne .Lbad
    bts %eax,%r8d
    mov (%r9,%rax,4),%eax
    mov (%r9,%r14,4),%r14d
    mov %rax,(%r10)
    mov %r14,8(%r10)
    add $16,%r10
    dec %r11
    jmp .Lnext
.Lbad:
    xor %eax,%eax
    ret
.Lok:
.size ht_sbind, .-ht_sbind
.section .note.GNU-stack,"",@progbits
