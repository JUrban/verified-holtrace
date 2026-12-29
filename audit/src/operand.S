/* Fetch one reference for e or f, then advance RDI and reduce RSI.
   R9 holds 2^59. Preserve RDX (classification tables) and R8 (slot
   base). Carry means failure. INC and DEC preserve the cleared carry
   from the short-reference bounds check. */
.text
.global ht_operand
.type ht_operand,@function
ht_operand:
    test %rsi,%rsi
    je .Lbad
    movzbl (%rdi),%r10d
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
    je .Lnegative
    movzbl (%rdx,%r10),%eax
    cmp $32,%eax
    jae .Lbad
    jmp .Ldigit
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
.size ht_operand,.-ht_operand
.section .note.GNU-stack,"",@progbits
