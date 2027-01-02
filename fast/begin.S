/* Reset the two lists and filters in constant time. Zero is reserved
   for refusal. In particular a stamp never wraps back to an old one.
   SysV arguments: assignment state, initial active mask. */
.text
.p2align 5
.globl ht_bin_begin
.type ht_bin_begin,@function
ht_bin_begin:
    mov 24(%rdi), %eax
    inc %eax
    jz .Lend
    mov %rsi,(%rdi)
    xor %edx,%edx
    mov %rdx,8(%rdi)
    mov %rdx,16(%rdi)
    mov %eax,24(%rdi)
    mov %edx,28(%rdi)
    mov %edx,32(%rdi)
.Lend:
    ret
.size ht_bin_begin,.-ht_bin_begin
.section .note.GNU-stack,"",@progbits
