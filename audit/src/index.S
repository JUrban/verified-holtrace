/* System V AMD64. Reference parser, zero-based newest-first distance.
   RDI bytes, RSI available (< UINT64_MAX), RDX classification tables,
   RCX declaration count. RDX = UINT64_MAX rejects. Otherwise RAX is the
   distance and RDX the exact remaining length including any delimiter
   except the one optional space after a base-32 magnitude. */
.text
.p2align 6
.global ht_index32
.type ht_index32,@function
ht_index32:
    test %rsi, %rsi
    je .Lreject
    movzbq (%rdi), %r8
    movzbq 256(%rdx,%r8), %rax
    test %rax, %rax
    je .Lnumber
    cmp %rax, %rcx
    jb .Lreject
    dec %rax
    lea -1(%rsi), %rdx
    ret
.Lreject:
    mov $-1, %rdx
    ret
.Lnumber:
    mov %rcx, %r9
    mov %rdi, %r10
    mov %rsi, %r11
    cmp $45, %r8
    jne .Lscan
    inc %rdi
    dec %rsi
.Lscan:
    /* Exact proved code up to but excluding RET. Does not touch R9-R11. */
    .incbin "build/scancore.bin"
    cmp %r11, %rdx
    jae .Lreject
    cmpb $45, (%r10)
    je .Lrelative
    cmp %r9, %rax
    jae .Lreject
    sub %rax, %r9
    lea -1(%r9), %rax
    cmpb $48, (%r10)
    jne .Lspace
    lea -1(%r11), %rcx
    cmp %rcx, %rdx
    jne .Lreject
    jmp .Lspace
.Lrelative:
    test %rax, %rax
    je .Lreject
    cmp %rax, %r9
    jb .Lreject
    cmpb $48, 1(%r10)
    je .Lreject
    dec %rax
.Lspace:
    test %rdx, %rdx
    je .Ldone
    sub %rdx, %r11
    cmpb $32, (%r10,%r11)
    jne .Ldone
    dec %rdx
.Ldone:
    ret
.size ht_index32, .-ht_index32
.section .note.GNU-stack,"",@progbits
