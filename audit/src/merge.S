/* System V, rdi and rsi are sorted parent lists, rdx the sorted claim.
   Each ends in UINT32_MAX. Drop ecx from the left and r8d from the right.
   Zero requests no deletion because ordinary IDs are positive. */
.text
.global ht_merge
.type ht_merge,@function
ht_merge:
    mov (%rdi),%r9d
    mov (%rsi),%r10d
    cmp %ecx,%r9d
    je .Lleft
    cmp %r8d,%r10d
    je .Lright
    mov %r9d,%eax
    cmp %r9d,%r10d
    cmovb %r10d,%eax
    cmp (%rdx),%eax
    jne .Lno
    cmp $-1,%eax
    je .Lyes
    add $4,%rdx
    cmp %r9d,%r10d
    ja .Lleft
    jb .Lright
    add $4,%rsi
.Lleft:
    add $4,%rdi
    jmp ht_merge
.Lright:
    add $4,%rsi
    jmp ht_merge
.Lno:
    xor %eax,%eax
    ret
.Lyes:
    mov $1,%eax
    ret
.size ht_merge, .-ht_merge
.section .note.GNU-stack,"",@progbits
