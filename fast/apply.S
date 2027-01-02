/* System V AMD64. COMB after validating both references and reserving
   the destination in the appropriate area. RDI, RSI and RDX point to
   the node, node-type and type tables. RCX, R8 and R9 are zero-extended
   function, argument and destination indices. Return 0 on type error. */
.text
.p2align 5
.globl ht_bin_apply
.type ht_bin_apply,@function
ht_bin_apply:
    mov (%rsi,%rcx,4), %eax
    mov (%rsi,%r8,4), %r10d
    shl $4, %rax
    cmpl $4, (%rdx,%rax)
    jne .Lbad
    cmp %r10d, 8(%rdx,%rax)
    jne .Lbad
    mov 12(%rdx,%rax), %eax
    mov %rcx, %rdx
    mov %r8, %r10
    shl $4, %rdx
    shl $4, %r10
    mov 8(%rdi,%rdx), %r11
    or 8(%rdi,%r10), %r11
    mov %eax, (%rsi,%r9,4)
    shl $4, %r9
    or $0x60000000, %ecx
    mov %ecx, (%rdi,%r9)
    mov %r8d, 4(%rdi,%r9)
    mov %r11, 8(%rdi,%r9)
    mov $1, %eax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_bin_apply,.-ht_bin_apply
.section .note.GNU-stack,"",@progbits
