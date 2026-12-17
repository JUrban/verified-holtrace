/* Collision-free big-endian token for at most 7 bytes. A leading
   one bit distinguishes lengths and embedded zeros. Longer input
   returns zero before reading memory. */
.text
.global ht_token
.type ht_token,@function
ht_token:
    mov $1,%eax
    cmp $7,%rsi
    ja .Llong
.Lloop:
    test %rsi,%rsi
    je .Lend
    movzbl (%rdi),%ecx
    shl $8,%rax
    add %rcx,%rax
    inc %rdi
    dec %rsi
    jmp .Lloop
.Llong:
    xor %eax,%eax
.Lend:
    ret
.size ht_token, .-ht_token
.section .note.GNU-stack,"",@progbits
