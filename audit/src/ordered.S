/* RDI points to the parameter rows of the decoded A descriptor.
   RSI counts rows. Require strict lexicographic order on raw octets. */
.text
.global ht_ordered
.type ht_ordered,@function
ht_ordered:
.Lrow:
    cmp $2,%rsi
    jb .Lok
    mov (%rdi),%rdx
    mov 8(%rdi),%rcx
    mov 16(%rdi),%r8
    mov 24(%rdi),%r9
.Lchar:
    test %r9,%r9
    je .Lbad
    test %rcx,%rcx
    je .Lnext
    movzbl (%rdx),%eax
    cmp (%r8),%al
    jb .Lnext
    ja .Lbad
    inc %rdx
    inc %r8
    dec %rcx
    dec %r9
    jmp .Lchar
.Lnext:
    add $16,%rdi
    dec %rsi
    jmp .Lrow
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.size ht_ordered,.-ht_ordered
.section .note.GNU-stack,"",@progbits
