/* Literal version 1 header. RAX = body length, RDI = body address.
   UINT64_MAX rejects. No reads until all eleven bytes are in range. */
.text
.global ht_header
.type ht_header,@function
ht_header:
    cmp $11,%rsi
    jb .Lbad
    movabs $0x65636172544c4f48,%rax
    cmp %rax,(%rdi)
    jne .Lbad
    cmpw $0x3120,8(%rdi)
    jne .Lbad
    cmpb $10,10(%rdi)
    jne .Lbad
    mov %rsi,%rax
    sub $11,%rax
    add $11,%rdi
    ret
.Lbad:
    mov $-1,%rax
    ret
.size ht_header, .-ht_header
.section .note.GNU-stack,"",@progbits
