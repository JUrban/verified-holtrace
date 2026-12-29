/* System V AMD64. RDI base, RSI used, RDX newest-first distance.
   Return {value,1} in RAX,RDX. Reject an unpopulated slot with {0,0}. */
.text
.global ht_get64
.type ht_get64,@function
ht_get64:
    sub %rdx,%rsi
    jbe .Lbad
    mov -8(%rdi,%rsi,8),%rax
    mov $1,%edx
    ret
.Lbad:
    xor %eax,%eax
    xor %edx,%edx
    ret
.size ht_get64, .-ht_get64
.section .note.GNU-stack,"",@progbits
