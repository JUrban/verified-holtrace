/* No binder on the candidate side may occur free in its replacement.
   RDI nodes, RSI candidate, RDX search scratch, RCX path position
   in 8-byte units, R8 path. Each frame has two 32-bit IDs followed
   by a saved mask. Only marked IDs denote binders. */
.text
.p2align 5
.globl ht_bin_exclude
.type ht_bin_exclude,@function
ht_bin_exclude:
    mov %rdx, %r9
    mov %r8, %r10
    mov %rcx, %r11
.Lnext:
    test %r11, %r11
    jz .Lok
    sub $2, %r11
    mov 4(%r10,%r11,8), %r8d
    test %r8d, %r8d
    jns .Lnext
    and $0x07ffffff, %r8d
    mov %r8d, %eax
    shl $4, %rax
    mov 8(%rdi,%rax), %rdx
    push %rsi
    push %r10
    push %r11
    xor %ecx, %ecx
    call .Lseek
    pop %r11
    pop %r10
    pop %rsi
    test %rax, %rax
    jz .Lnext
    xor %eax, %eax
    ret
.Lok:
    mov $1, %eax
    ret
.size ht_bin_exclude,.-ht_bin_exclude
.Lseek:
    .incbin "build/bin_seek.bin"
.section .note.GNU-stack,"",@progbits
