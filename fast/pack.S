/* Copy a nonempty hypothesis list to a fresh block. Scan backwards
   with the same indices on both sides. The header records the count
   and the OR of the nodes' free-variable summaries. Return the supplied
   success word, or zero if a permanent set refers to a temporary ID.
   SysV: nodes, destination, list, length, success word, permanent. */
.text
.p2align 5
.globl ht_bin_pack
.type ht_bin_pack,@function
ht_bin_pack:
    mov %ecx,(%rsi)
    xor %eax,%eax
.Lnext:
    dec %rcx
    mov (%rdx,%rcx,4),%r10d
    test %r9,%r9
    jz .Lcopy
    cmp $4194304,%r10d
    jb .Lbad
.Lcopy:
    mov %r10d,12(%rsi,%rcx,4)
    shl $4,%r10
    or 8(%rdi,%r10),%rax
    test %rcx,%rcx
    jne .Lnext
    mov %rax,4(%rsi)
    mov %r8,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_bin_pack,.-ht_bin_pack
.section .note.GNU-stack,"",@progbits
