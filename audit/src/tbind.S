/* Each wire pair contains an old and a new type slot. Resolve both
   slots in place and require a variable tag for every old type,
   including any shadowed entry. RDI points to the type dictionary
   and RSI to the slot array. RDX points at RCX pairs. */
.text
.global ht_tbind
.type ht_tbind,@function
ht_tbind:
    mov %rdx,%r10
    mov %rcx,%r11
.Lnext:
    test %r11,%r11
    je .Lok
    mov (%r10),%rax
    mov 8(%r10),%r14
    mov (%rsi,%rax,8),%rax
    mov (%rsi,%r14,8),%r14
    mov %rax,%r15
    dec %r15
    shl $4,%r15
    mov (%rdi,%r15),%r15
    shr $62,%r15
    cmp $1,%r15
    jne .Lbad
    mov %rax,(%r10)
    mov %r14,8(%r10)
    add $16,%r10
    dec %r11
    jmp .Lnext
.Lbad:
    xor %eax,%eax
    ret
.Lok:
.size ht_tbind, .-ht_tbind
.section .note.GNU-stack,"",@progbits
