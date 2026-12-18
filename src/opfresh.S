/* Reject redefinition of any operator, even at a different arity.
   The row and byte layout agrees with ht_tylookup. */
.text
.global ht_opfresh
.type ht_opfresh,@function
ht_opfresh:
.Lrow:
    test %rcx,%rcx
    je .Lfresh
    cmp %rsi,8(%rdx)
    jne .Llater
    mov (%rdx),%r9
    mov %rsi,%r10
.Lchar:
    test %r10,%r10
    je .Lfound
    dec %r10
    movzbq (%rdi,%r10),%r11
    cmp (%r9,%r10),%r11b
    jne .Llater
    jmp .Lchar
.Llater:
    add $32,%rdx
    dec %rcx
    jmp .Lrow
.Lfound:
    xor %eax,%eax
    ret
.Lfresh:
    mov $1,%eax
    ret
.size ht_opfresh, .-ht_opfresh
.section .note.GNU-stack,"",@progbits
