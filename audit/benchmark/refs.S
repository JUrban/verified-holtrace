/* Experimental decoder for the e/f payload. Keep the two input
   tables in registers. For each operand advance RDI and decrease RSI
   by the consumed byte count, carry set only on failure. */
.text
.global ht_args32
.type ht_args32,@function
ht_args32:
    push %r9
    movabs $0x800000000000000,%r9
#if HT_REFS & 2
    cmp $3,%rsi
    jb .Lnone
    cmpb $48,(%rdi)
    jne .Lone
    test %rcx,%rcx
    je .Lnone
    movzbl 1(%rdi),%eax
    cmpb $32,(%rdx,%rax)
    jb .Lnone
    inc %rdi
    dec %rsi
    cmp $32,%al
    jne .Lread0
    inc %rdi
    dec %rsi
.Lread0:
    mov (%r8),%rax
    jmp .Lterms
.Lone:
    cmpw $0x2031,(%rdi)
    jne .Ltype
    cmp $2,%rcx
    jb .Lnone
    add $2,%rdi
    sub $2,%rsi
    mov 8(%r8),%rax
    jmp .Lterms
#endif
.Ltype:
    call .Lnext
    jc .Lnone
.Lterms:
    push %rax
    mov 8(%rsp),%rcx
    mov 24(%rsp),%r8
    call .Lnext
    jc .Lfirst
    push %rax
    mov 16(%rsp),%rcx
    call .Lnext
    jc .Lsecond
    test %rsi,%rsi
    jne .Lsecond
    mov %rax,%rcx
    pop %rax
    pop %rdx
    pop %r9
    ret
.Lsecond:
    pop %rax
.Lfirst:
    pop %rax
.Lnone:
    pop %r9
    mov $-1,%rdx
    ret

.Lnext:
    test %rsi,%rsi
    je .Lbad
    movzbl (%rdi),%r10d
#if HT_REFS & 1
    movzbl (%rdx,%r10),%eax
    cmp $32,%eax
    jb .Ldigit
#endif
    movzbl 256(%rdx,%r10),%eax
    test %eax,%eax
    je .Lnumber
    sub %rax,%rcx
    jb .Lbad
    inc %rdi
    dec %rsi
    mov (%r8,%rcx,8),%rax
    ret
.Lbad:
    xor %eax,%eax
    sub $1,%eax
    ret
.Lnumber:
    cmp $45,%r10d
#if HT_REFS & 1
    jne .Lbad
#else
    je .Lnegative
    movzbl (%rdx,%r10),%eax
    cmp $32,%eax
    jae .Lbad
    jmp .Ldigit
#endif
.Lnegative:
    dec %rsi
    je .Lbad
    inc %rdi
    movzbl (%rdi),%r11d
    movzbl (%rdx,%r11),%eax
    test %eax,%eax
    je .Lbad
    cmp $32,%eax
    jae .Lbad
.Ldigit:
    inc %rdi
    dec %rsi
    je .Lfinish
    movzbl (%rdi),%r11d
    movzbl (%rdx,%r11),%r11d
    cmp $32,%r11d
    jae .Lspace
    test %eax,%eax
    je .Lbad
.Lshift:
    shl $5,%rax
    add %r11,%rax
    inc %rdi
    dec %rsi
    je .Lfinish
    movzbl (%rdi),%r11d
    movzbl (%rdx,%r11),%r11d
    cmp $32,%r11d
    jae .Lspace
    cmp %r9,%rax
    jb .Lshift
    jmp .Lbad
.Lspace:
    cmpb $32,(%rdi)
    jne .Lfinish
    inc %rdi
    dec %rsi
.Lfinish:
    cmp $45,%r10d
    je .Lrelative
    cmp %rcx,%rax
    jae .Lbad
    mov (%r8,%rax,8),%rax
    test %rax,%rax
    ret
.Lrelative:
    sub %rax,%rcx
    jb .Lbad
    mov (%r8,%rcx,8),%rax
    ret
    .org 419,0x90
.size ht_args32,.-ht_args32
.section .note.GNU-stack,"",@progbits
