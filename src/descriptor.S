/* RDI and RSI give the suffix of A following the three indices.
   Store up to RCX (pointer, length) rows beginning at RDX.
   Return the number of fields, including op, abs and rep, or zero. */
.text
.global ht_descriptor
.type ht_descriptor,@function
ht_descriptor:
    test %rsi,%rsi
    je .Lbad
    movzbq (%rdi),%rax
    cmp $93,%rax
    jne .Lbad
    inc %rdi
    dec %rsi
    xor %r8d,%r8d
.Lmore:
    test %rcx,%rcx
    je .Lbad
    mov %rdi,%r9
    call .Lfield
    test %rax,%rax
    je .Lbad
    mov %r9,(%rdx)
    mov %rax,8(%rdx)
    add $16,%rdx
    dec %rcx
    inc %r8
    test %rsi,%rsi
    jne .Lmore
    cmp $3,%r8
    jb .Lbad
    mov %r8,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lfield:
    .incbin "build/dfield.bin"
.size ht_descriptor, .-ht_descriptor
.section .note.GNU-stack,"",@progbits
