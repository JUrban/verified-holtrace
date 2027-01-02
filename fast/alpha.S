/* Compare two graph nodes up to bound variable names. SysV:
   RDI nodes, RSI types of nodes, EDX and ECX roots, R8 scratch.
   R9 counts 8-byte words. Each frame has two 32-bit child IDs or two
   marked binder IDs. Only a binder saves the previous mask in word 2.
   R10 covers both sides of every changed binding on the current path. */
.text
.p2align 5
.globl ht_bin_alpha
.type ht_bin_alpha,@function
ht_bin_alpha:
    xor %r9d, %r9d
    xor %r10d, %r10d
.Lvisit:
    mov %edx, %eax
    shl $4, %rax
    cmp %edx, %ecx
    jne .Linspect
    test %r10, 8(%rdi,%rax)
    jz .Lpop
.Linspect:
    mov (%rdi,%rax), %r11d
    cmp $0x60000000, %r11d
    jb .Lleaf
    cmp $0x10000000, %r9
    jae .Lbad
    shl $4, %rcx
    mov (%rdi,%rcx), %edx
    test %r11d, %r11d
    js .Lbind
    cmp $0x60000000, %edx
    jb .Lbad
    test %edx, %edx
    js .Lbad
    mov 4(%rdi,%rax), %eax
    mov %eax, (%r8,%r9,8)
    mov 4(%rdi,%rcx), %eax
    mov %eax, 4(%r8,%r9,8)
    mov %edx, %ecx
    and $0x07ffffff, %ecx
    mov %r11d, %edx
    and $0x07ffffff, %edx
    add $2, %r9
    jmp .Lvisit
.Lbind:
    test %edx, %edx
    jns .Lbad
    mov %r11d, (%r8,%r9,8)
    mov %edx, 4(%r8,%r9,8)
    mov %r10, 8(%r8,%r9,8)
    and $0x07ffffff, %r11d
    and $0x07ffffff, %edx
    mov (%rsi,%r11,4), %r10d
    cmp (%rsi,%rdx,4), %r10d
    jne .Lbad
    mov 8(%r8,%r9,8), %r10
    cmp %r11d, %edx
    je .Lbody
    shl $4, %r11
    shl $4, %rdx
    or 8(%rdi,%r11), %r10
    or 8(%rdi,%rdx), %r10
.Lbody:
    mov 4(%rdi,%rax), %edx
    mov 4(%rdi,%rcx), %ecx
    add $2, %r9
    jmp .Lvisit
.Lleaf:
    or $0x80000000, %edx
    or $0x80000000, %ecx
    mov %r9, %rax
.Lscan:
    test %rax, %rax
    jz .Lfree
    sub $2, %rax
    cmp %edx, (%r8,%rax,8)
    je .Lbound
    cmp %ecx, 4(%r8,%rax,8)
    jne .Lscan
.Lbad:
    xor %eax, %eax
    ret
.Lfree:
    cmp %edx, %ecx
    jne .Lbad
    jmp .Lpop
.Lbound:
    cmp %ecx, 4(%r8,%rax,8)
    jne .Lbad
.Lpop:
    test %r9, %r9
    jz .Lequal
    sub $2, %r9
    mov (%r8,%r9,8), %edx
    test %edx, %edx
    js .Lunbind
    mov 4(%r8,%r9,8), %ecx
    jmp .Lvisit
.Lunbind:
    mov 8(%r8,%r9,8), %r10
    jmp .Lpop
.Lequal:
    mov $1, %eax
    ret
.size ht_bin_alpha,.-ht_bin_alpha
.section .note.GNU-stack,"",@progbits
