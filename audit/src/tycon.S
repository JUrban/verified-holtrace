/* b payloads for the pure model. No binary constructor fits in fewer
   than six bytes. A canonical arity of two occupies a single digit
   and may consume one separating space. RAX = key or UINT64_MAX. */
.text
.global ht_tycon32
.type ht_tycon32,@function
ht_tycon32:
    cmp $6,%rsi
    jb .Lshort
    movzbq (%rdi),%rax
    cmp $50,%rax
    jne .Lbad
    movzbq 1(%rdi),%rax
    movzbq (%rdx,%rax),%r9
    cmp $32,%r9
    jne .Lbad
    inc %rdi
    dec %rsi
    cmp $32,%rax
    jne .Lfun
    inc %rdi
    dec %rsi
    jmp .Lfun
.Lshort:
    call .Ltoken
    movabs $0x0130626f6f6c,%rcx
    cmp %rcx,%rax
    je .Lbool
    movabs $0x0130696e64,%rcx
    cmp %rcx,%rax
    jne .Lbad
    mov $1,%eax
    ret
.Lbool:
    xor %eax,%eax
    ret
.Lbad:
    mov $-1,%rax
    ret
.Lfun:
    .incbin "build/funcode.bin"
.set .Ltoken, .Lfun+72
.size ht_tycon32, .-ht_tycon32
.section .note.GNU-stack,"",@progbits
