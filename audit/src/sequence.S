/* System V. Decode a full payload to absolute positions in wire order.
   Return the length in words, or UINT64_MAX on malformed input or overflow. */
.text
.p2align 5
.global ht_sequence
.type ht_sequence,@function
ht_sequence:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    lea (%rdi,%rsi),%rbx
    xor %ebp,%ebp
    mov %rdx,%r12
    mov %rcx,%r13
    mov %r8,%r14
    mov %r9,%r15
    call .Lseries
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.Lseries:
    .incbin "build/seriescode.bin"
.size ht_sequence, .-ht_sequence
.section .note.GNU-stack,"",@progbits
