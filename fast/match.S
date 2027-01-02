/* Fast instance comparison. RDI nodes, RSI node types, RDX substitution
   state, ECX pattern, R8D candidate, R9 work (2^27 pairs of dwords).
   Return 1 after the walk, 0 to reject, 2 to recheck the *whole* pair
   using general matching. The caller must still check capture before
   using an instance. A retry keeps earlier assignments and binders. */
.text
.p2align 5
.globl ht_bin_match
.type ht_bin_match,@function
ht_bin_match:
    xor %r10d, %r10d
.Lvisit:
    mov %ecx, %r11d
    shl $4, %r11
    mov (%rdx), %rax
    test %rax, 8(%rdi,%r11)
    jz .Lskip
    mov (%rdi,%r11), %eax
    cmp $0x60000000, %eax
    jb .Lvar
    shl $4, %r8
    test %eax, %eax
    js .Labs
    mov %eax, %ecx
    and $0x07ffffff, %ecx
    mov (%rdi,%r8), %eax
    cmp $0x60000000, %eax
    jb .Lbad
    test %eax, %eax
    js .Lbad
    /* A shared function untouched by this substitution needs no
       comparison. Tail-walk its argument without pushing a pair. */
    and $0x07ffffff, %eax
    cmp %ecx, %eax
    jne .Lpush
    shl $4, %rax
    mov 8(%rdi,%rax), %rax
    test %rax, (%rdx)
    jnz .Lsame
    mov 4(%rdi,%r11), %ecx
    mov 4(%rdi,%r8), %r8d
    jmp .Lvisit
.Lsame:
    mov %ecx, %eax
.Lpush:
    cmp $0x08000000, %r10
    jae .Lbad
    mov 4(%rdi,%r11), %r11d
    mov %r11d, (%r9,%r10,8)
    mov 4(%rdi,%r8), %r11d
    mov %r11d, 4(%r9,%r10,8)
    mov %eax, %r8d
    inc %r10
    jmp .Lvisit
.Lskip:
    cmp %ecx, %r8d
    jne .Lretry
.Lpop:
    test %r10, %r10
    jz .Lok
    dec %r10
    mov (%r9,%r10,8), %ecx
    mov 4(%r9,%r10,8), %r8d
    jmp .Lvisit
.Lvar:
    shr $29, %eax
    cmp $1, %eax
    jne .Lbad
    mov 24(%rdx), %eax
    cmp %eax, 327744(%rdx,%rcx,8)
    jne .Lassign
    cmp %r8d, 327748(%rdx,%rcx,8)
    je .Lpop
.Lretry:
    mov $2, %eax
    ret
.Lassign:
    mov 28(%rdx), %r11d
    cmp $65536, %r11d
    jae .Lbad
    mov (%rsi,%rcx,4), %eax
    cmp (%rsi,%r8,4), %eax
    jne .Lbad
    mov %ecx, 65600(%rdx,%r11,4)
    inc %r11d
    mov %r11d, 28(%rdx)
    mov 24(%rdx), %eax
    mov %eax, 327744(%rdx,%rcx,8)
    mov %r8d, 327748(%rdx,%rcx,8)
    shl $4, %r8
    mov 8(%rdi,%r8), %rax
    or %rax, 8(%rdx)
    jmp .Lpop
.Labs:
    cmp (%rdi,%r8), %eax
    jne .Lretry
    mov 4(%rdi,%r11), %ecx
    mov 4(%rdi,%r8), %r8d
    mov 32(%rdx), %r11d
    cmp $16384, %r11d
    jae .Lbad
    and $0x07ffffff, %eax
    mov %eax, 64(%rdx,%r11,4)
    inc %r11d
    mov %r11d, 32(%rdx)
    shl $4, %rax
    mov 8(%rdi,%rax), %rax
    or %rax, 16(%rdx)
    jmp .Lvisit
.Lbad:
    xor %eax, %eax
    ret
.Lok:
    mov $1, %eax
    ret
.size ht_bin_match,.-ht_bin_match
.section .note.GNU-stack,"",@progbits
