/* Read-only tail of the binary rule validators. Lists are half-open
   intervals of absolute slot numbers. The named ID is the high half
   of a typed slot. Its projection is a 32-bit key.
   RDI/RCX left, RSI/R8 right, RDX/R9 claim, R10 slots, R11 cache.
   XMM0 low half and R15 are the two omitted keys (-2 for none).
   Private convention. Also clobbers RBP and R14. */
.text
.global ht_weave
.type ht_weave,@function
ht_weave:
    movq %xmm0,%r14
    mov $-1,%rax
    cmp %rdi,%rcx
    je .Lright
    mov (%rdi),%rax
    mov 4(%r10,%rax,8),%eax
    mov (%r11,%rax,4),%eax
    cmp %r14,%rax
    je .Ldrop_left
.Lright:
    mov $-1,%rbp
    cmp %rsi,%r8
    je .Lclaimed
    mov (%rsi),%rbp
    mov 4(%r10,%rbp,8),%ebp
    mov (%r11,%rbp,4),%ebp
    cmp %r15,%rbp
    je .Ldrop_right
.Lclaimed:
    cmp %rdx,%r9
    je .Lend
    mov (%rdx),%r14
    mov 4(%r10,%r14,8),%r14d
    mov (%r11,%r14,4),%r14d
    add $8,%rdx
    cmp %r14,%rax
    jne .Lonly_right
    add $8,%rdi
    cmp %r14,%rbp
    jne ht_weave
.Ldrop_right:
    add $8,%rsi
    jmp ht_weave
.Lonly_right:
    cmp %r14,%rbp
    je .Ldrop_right
    jmp .Lno
.Ldrop_left:
    add $8,%rdi
    jmp ht_weave
.Lend:
    cmp %rdi,%rcx
    jne .Lno
    cmp %rsi,%r8
    jne .Lno
    mov $1,%eax
    ret
.Lno:
    xor %eax,%eax
    ret
.size ht_weave, .-ht_weave
.section .note.GNU-stack,"",@progbits
