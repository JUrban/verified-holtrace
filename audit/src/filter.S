/* R8 points to one bucket, whose low half is a one-based head ID.
   The high half records all low-five-bit key residues in that chain.
   Empty chains have zero mask. Only a clear bit implies absence.
   The caller keeps the capacity below 2^31. */
.text
.global ht_filter
.type ht_filter,@function
ht_filter:
    mov (%r8),%r9
    mov %ecx,%eax
    and $31,%eax
    add $32,%eax
    bts %rax,%r9
    mov %r9d,%eax
    jc .Lwalk
.Lmiss:
    cmp %edx,%esi
    jae .Lbad
    lea (%rsi,%rsi),%edx
    mov %rcx,(%rdi,%rdx,8)
    mov %rax,8(%rdi,%rdx,8)
    lea 1(%rsi),%eax
    mov %r9,(%r8)
    mov %eax,(%r8)
    ret
.Lbad:
    xor %eax,%eax
    ret
.Lwalk:
    lea -2(%rax,%rax),%r10
    cmp (%rdi,%r10,8),%rcx
    je .Lret
    mov 8(%rdi,%r10,8),%rax
    test %rax,%rax
    jne .Lwalk
    mov %r9d,%eax
    jmp .Lmiss
.Lret:
    ret
.size ht_filter, .-ht_filter
.section .note.GNU-stack,"",@progbits
