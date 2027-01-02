/* Explicit pair before matching. SysV: nodes, types of nodes, state,
   variable ID, value ID, packed ends. Repeated keys replace their
   earlier values here. Once matching starts every assignment is fixed. */
.text
.p2align 5
.globl ht_bin_pair
.type ht_bin_pair,@function
ht_bin_pair:
    mov %r9,%rax
    shr $32,%rax
    test %ecx,%ecx
    jz .Lbad
    mov %r9d,%r10d
    cmp $4194304,%ecx
    cmovae %eax,%r10d
    cmp %r10d,%ecx
    jae .Lbad
    test %r8d,%r8d
    jz .Lbad
    cmp $4194304,%r8d
    cmovb %r9d,%eax
    cmp %eax,%r8d
    jae .Lbad
    mov %rcx,%r10
    shl $4,%r10
    mov (%rdi,%r10),%eax
    shr $29,%eax
    cmp $1,%eax
    jne .Lbad
    mov (%rsi,%rcx,4),%eax
    cmp (%rsi,%r8,4),%eax
    jne .Lbad
    mov 28(%rdx),%r11d
    cmp $65536,%r11d
    jae .Lbad
    mov 8(%rdi,%r10),%rax
    or %rax,(%rdx)
    mov %ecx,65600(%rdx,%r11,4)
    inc %r11d
    mov %r11d,28(%rdx)
    mov 24(%rdx),%eax
    mov %eax,327744(%rdx,%rcx,8)
    mov %r8d,327748(%rdx,%rcx,8)
    shl $4,%r8
    mov 8(%rdi,%r8),%rax
    or %rax,8(%rdx)
    mov $1,%eax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_bin_pair,.-ht_bin_pair
.section .note.GNU-stack,"",@progbits
