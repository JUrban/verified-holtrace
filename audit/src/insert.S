/* System V AMD64. Append to a chosen hash bucket after a lookup miss.
   RDI records, RSI initialized count, RDX capacity, RCX fresh key,
   R8 address of bucket head. Returns new one-based ID, or zero on full. */
.text
.global ht_insert64
.type ht_insert64,@function
ht_insert64:
    xor %eax,%eax
    cmp %rdx,%rsi
    jae .Ldone
    mov (%r8),%r9
    lea (%rsi,%rsi),%rdx
    mov %rcx,(%rdi,%rdx,8)
    mov %r9,8(%rdi,%rdx,8)
    lea 1(%rsi),%rax
    mov %rax,(%r8)
.Ldone:
    ret
.size ht_insert64, .-ht_insert64
.section .note.GNU-stack,"",@progbits
