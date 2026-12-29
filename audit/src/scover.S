/* Every cell in R9..R11 must match some cell in R15..R14.
   RBP selects which range receives the substitution. */
.text
.global ht_scover
.type ht_scover,@function
ht_scover:
.Louter:
    cmp %r11,%r9
    je .Lok
    mov %r15,%r10
.Lseek:
    cmp %r14,%r10
    je .Lbad
    call .Lcompare
    test %rax,%rax
    jnz .Lfound
    add $8,%r10
    jmp .Lseek
.Lfound:
    add $8,%r9
    jmp .Louter
.Lbad:
    xor %eax,%eax
    ret
.Lok:
    mov $1,%eax
    ret
.Lcompare:
    .incbin "build/rawscompare.bin"
.size ht_scover, .-ht_scover
.section .note.GNU-stack,"",@progbits
