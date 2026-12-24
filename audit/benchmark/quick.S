/* Alternative decoders for a single reference. Preserve the ABI and
   the 292-byte slot so the same probe can replace every copy. */
.text
.global ht_index32
.type ht_index32,@function
ht_index32:
    test %rsi,%rsi
    je .Lreject
    movzbl (%rdi),%r8d
#if HT_QUICK == 2
    movzbl (%rdx,%r8),%eax
    cmp $32,%eax
    jb .Lpositive
#elif HT_QUICK == 3
    cmp $48,%r8d
    je .Lzero
#endif
    movzbl 256(%rdx,%r8),%eax
    test %eax,%eax
    je .Lnumber
    cmp %rax,%rcx
    jb .Lreject
    dec %eax
    lea -1(%rsi),%rdx
    ret
.Lreject:
    mov $-1,%rdx
    ret
#if HT_QUICK == 3
.Lzero:
    test %rcx,%rcx
    je .Lreject
    lea -1(%rcx),%rax
    dec %rsi
    je .Lend
    movzbl 1(%rdi),%r8d
    cmpb $32,(%rdx,%r8)
    jb .Lreject
    jmp .Lspace
#endif
.Lnumber:
    cmp $45,%r8d
#if HT_QUICK == 2
    jne .Lreject
#else
    je .Lnegative
    movzbl (%rdx,%r8),%eax
    cmp $32,%eax
    jae .Lreject
#endif
#if HT_QUICK != 2
    jmp .Lpositive
#endif
.Lnegative:
    dec %rsi
    je .Lreject
    inc %rdi
    movzbl (%rdi),%r10d
    movzbl (%rdx,%r10),%eax
    test %eax,%eax
    je .Lreject
    cmp $32,%eax
    jae .Lreject
.Lpositive:
    inc %rdi
    dec %rsi
    je .Lfinish
    movzbl (%rdi),%r10d
    movzbl (%rdx,%r10),%r11d
    cmp $32,%r11d
    jae .Lfinish
    test %eax,%eax
    je .Lreject
.Lmore:
    shl $5,%rax
    add %r11,%rax
    inc %rdi
    dec %rsi
    je .Lfinish
    movzbl (%rdi),%r10d
    movzbl (%rdx,%r10),%r11d
    cmp $32,%r11d
    jae .Lfinish
    mov %rax,%r9
    shr $59,%r9
    je .Lmore
    jmp .Lreject
.Lfinish:
    cmp $45,%r8d
    je .Lrelative
    sub %rax,%rcx
    jbe .Lreject
    lea -1(%rcx),%rax
    jmp .Ltail
.Lrelative:
    cmp %rax,%rcx
    jb .Lreject
    dec %rax
.Ltail:
    test %rsi,%rsi
    je .Lend
    mov %r10d,%r8d
.Lspace:
    cmp $32,%r8d
    jne .Lend
    dec %rsi
.Lend:
    mov %rsi,%rdx
    ret
    .org 292,0x90
.size ht_index32,.-ht_index32
.section .note.GNU-stack,"",@progbits
