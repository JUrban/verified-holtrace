/* Inline equality destructor. RAX = typed slot, RDX = term records.
   On success continue at the next byte with operand IDs in R8 and R9.
   Otherwise return zero directly to the claim publisher. */
.text
.global ht_equation
.type ht_equation,@function
ht_equation:
    shr $32,%rax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%r9d
    and $0x7fffffff,%r9d
    shr $31,%rax
    and $0x7fffffff,%eax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%r8d
    and $0x7fffffff,%r8d
    shr $31,%rax
    and $0x7fffffff,%eax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    shr $31,%rax
    mov $0x80000000,%r10d
    cmp %r10,%rax
    je .Lyes
.Lno:
    xor %eax,%eax
    ret
.Lyes:
.size ht_equation, .-ht_equation
.section .note.GNU-stack,"",@progbits
