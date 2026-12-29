/* One nonempty name terminated by ']'. Return length in RAX, advance
   RDI/RSI past the delimiter. Zero rejects. */
.text
.global ht_dfield
.type ht_dfield,@function
ht_dfield:
    xor %eax,%eax
.Lbyte:
    test %rsi,%rsi
    je .Lbad
    movzbq (%rdi),%r10
    inc %rdi
    dec %rsi
    cmp $93,%r10
    je .Lexit
    inc %rax
    jmp .Lbyte
.Lbad:
    xor %eax,%eax
.Lexit:
    ret
.size ht_dfield, .-ht_dfield
.section .note.GNU-stack,"",@progbits
