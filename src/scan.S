/* System V AMD64. Maximal uppercase base-32 prefix scan.
   RDI bytes, RSI available (< UINT64_MAX), RDX digit table (32 for other).
   Return {RAX value, RDX remaining}. RDX = UINT64_MAX signals overflow. */
.text
.p2align 6
.global ht_scan32
.type ht_scan32,@function
ht_scan32:
    xor %eax, %eax
    /* The first ten bits always fit. */
    .rept 2
    test %rsi, %rsi
    je .Lend
    movzbq (%rdi), %rcx
    movzbq (%rdx,%rcx), %rcx
    cmp $32, %rcx
    je .Lend
    shl $5, %rax
    lea (%rcx,%rax), %rax
    inc %rdi
    dec %rsi
    .endr
.Ltest:
    test %rsi, %rsi
    je .Lend
    movzbq (%rdi), %rcx
    movzbq (%rdx,%rcx), %rcx
    cmp $32, %rcx
    je .Lend
    mov %rax, %r8
    shr $59, %r8
    jne .Loverflow
    shl $5, %rax
    add %rcx, %rax
    inc %rdi
    dec %rsi
    jmp .Ltest
.Loverflow:
    mov $-1, %rsi
.Lend:
    mov %rsi, %rdx
    ret
.size ht_scan32, .-ht_scan32
.section .note.GNU-stack,"",@progbits
