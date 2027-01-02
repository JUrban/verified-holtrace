/* Append a theorem. SysV: theorem base, selected free index, persistent
   flag, left side (or formula), right side (or zero), hypothesis handle.
   A persistent singleton has to retain the node inside the tag. */
.text
.p2align 5
.globl ht_bin_publish
.type ht_bin_publish,@function
ht_bin_publish:
    test %edx,%edx
    jz .Lshort
    cmp $134217664,%esi
    jae .Lbad
    cmp $4194304,%ecx
    jb .Lbad
    test %r8d,%r8d
    jz .Lhyp
    cmp $4194304,%r8d
    jb .Lbad
.Lhyp:
    mov %r9d,%eax
    test %eax,%eax
    jz .Lwrite
    jns .Lmany
    and $134217727,%eax
.Lmany:
    cmp $4194304,%eax
    jae .Lwrite
.Lbad:
    xor %eax,%eax
    ret
.Lshort:
    cmp $4194240,%esi
    jae .Lbad
.Lwrite:
    shl $4,%rsi
    mov %ecx,(%rdi,%rsi)
    mov %r8d,4(%rdi,%rsi)
    mov %r9d,8(%rdi,%rsi)
    mov $1,%eax
    ret
.size ht_bin_publish,.-ht_bin_publish
.section .note.GNU-stack,"",@progbits
