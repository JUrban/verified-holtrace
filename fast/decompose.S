/* Canonical theorem representation. Input: nodes and one live ID.
   Return right:left for ((= left) right), or zero:original otherwise.
   Each child is read only after the parent tag test. */
.text
.p2align 5
.globl ht_bin_decompose
.type ht_bin_decompose,@function
ht_bin_decompose:
    mov %esi,%eax
    shl $4,%rsi
    mov (%rdi,%rsi),%ecx
    mov %ecx,%edx
    shr $29,%edx
    cmp $3,%edx
    jne .Lend
    and $134217727,%ecx
    shl $4,%rcx
    mov (%rdi,%rcx),%r8d
    mov %r8d,%edx
    shr $29,%edx
    cmp $3,%edx
    jne .Lend
    and $134217727,%r8d
    shl $4,%r8
    cmpl $0x40000001,(%rdi,%r8)
    jne .Lend
    mov 4(%rdi,%rsi),%eax
    shl $32,%rax
    mov 4(%rdi,%rcx),%edx
    or %rdx,%rax
.Lend:
    ret
.size ht_bin_decompose,.-ht_bin_decompose
.section .note.GNU-stack,"",@progbits
