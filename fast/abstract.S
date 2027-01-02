/* System V AMD64. First six arguments as for ht_bin_comb. The seventh
   word is the result type with its keep bit, followed by the type count.
   The eighth is the base of the 2^27 dword work array. */
.text
.p2align 5
.globl ht_bin_abs
.type ht_bin_abs,@function
ht_bin_abs:
    .incbin "build/bin_guard.bin"
.Lcheck:
    mov 8(%rsp), %eax
    and $0x7fffffff, %eax
    cmp 12(%rsp), %eax
    jae .Lbad
    shl $4, %rax
    cmpl $4, (%rdx,%rax)
    jne .Lbad
    mov (%rsi,%rcx,4), %r10d
    cmp %r10d, 8(%rdx,%rax)
    jne .Lbad
    mov (%rsi,%r8,4), %r10d
    cmp %r10d, 12(%rdx,%rax)
    jne .Lbad
    mov %rcx, %rdx
    shl $4, %rdx
    mov (%rdi,%rdx), %eax
    shr $29, %eax
    cmp $1, %eax
    jne .Lbad
    mov 8(%rdi,%rdx), %rdx
    mov %r8, %r10
    shl $4, %r10
    mov 8(%rdi,%r10), %r10
    test %rdx, %r10
    jz .Lwrite
    cmpl $0, 8(%rsp)
    js .Lwrite
    push %rsi
    push %r8
    push %r9
    mov %r8, %rsi
    xor %r8d, %r8d
    mov 40(%rsp), %r9
    call .Lseek
.Lresume:
    pop %r9
    pop %r8
    pop %rsi
    mov %r8, %r10
    shl $4, %r10
    mov 8(%rdi,%r10), %r10
    test %eax, %eax
    jnz .Lwrite
    not %rdx
    and %rdx, %r10
.Lwrite:
    mov 8(%rsp), %eax
    and $0x7fffffff, %eax
    mov %eax, (%rsi,%r9,4)
    shl $4, %r9
    or $0x80000000, %ecx
    mov %ecx, (%rdi,%r9)
    mov %r8d, 4(%rdi,%r9)
    mov %r10, 8(%rdi,%r9)
    mov $1, %eax
    ret
.Lbad:
    xor %eax, %eax
    ret
.size ht_bin_abs,.-ht_bin_abs
.Lseek:
    .incbin "build/bin_seek.bin"
.section .note.GNU-stack,"",@progbits
