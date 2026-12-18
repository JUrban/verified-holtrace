/* Look up an A parameter in the type graph. RDI names, RSI type
   records, RDX record count, RCX bytes, R8 length. Return the type
   ID or zero. Scan from the oldest entries, where common variables
   first appear. Type graph tags are 0, 1, 2 so bit 62 selects Tyvar. */
.text
.global ht_tvfind
.type ht_tvfind,@function
ht_tvfind:
    xor %eax,%eax
.Lrow:
    test %rdx,%rdx
    je .Lbad
    inc %rax
    mov (%rsi),%r9
    bt $62,%r9
    jnc .Lnext
    shr $31,%r9
    and $0x7fffffff,%r9d
    mov %rcx,%r10
    mov %r8,%r11
.Lchar:
    test %r11,%r11
    je .Lend
    test %r9,%r9
    je .Lnext
    dec %r9
    shl $4,%r9
    mov (%rdi,%r9),%r9
    cmp (%r10),%r9b
    jne .Lnext
    shr $8,%r9
    inc %r10
    dec %r11
    jmp .Lchar
.Lend:
    test %r9,%r9
    je .Lok
.Lnext:
    add $16,%rsi
    dec %rdx
    jmp .Lrow
.Lbad:
    xor %eax,%eax
.Lok:
    ret
.size ht_tvfind,.-ht_tvfind
.section .note.GNU-stack,"",@progbits
