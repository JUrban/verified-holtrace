/* System V AMD64. Append one word to an ascending array.
   RDI base, RSI used, RDX capacity, RCX value.
   Return new length, or zero with no store if full or used > capacity. */
.text
.global ht_put64
.type ht_put64,@function
ht_put64:
    xor %eax,%eax
    cmp %rdx,%rsi
    jae .Ldone
    mov %rcx,(%rdi,%rsi,8)
    lea 1(%rsi),%rax
.Ldone:
    ret
.size ht_put64, .-ht_put64
.section .note.GNU-stack,"",@progbits
