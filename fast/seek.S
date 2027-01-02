/* A free variable query. RDI = node base, RSI = root ID, RDX = filter
   mask, RCX = excluded variable (or 0), R8 = requested variable (or 0),
   R9 = work array of 2^27 dwords. Return 0 only for absence. A pending
   argument is its ID, an enclosing binder is its ID with bit 31 set.
   The two kinds share the same stack. */
.text
.p2align 5
.globl ht_bin_seek
.type ht_bin_seek,@function
ht_bin_seek:
    xor %r10d, %r10d
.Lvisit:
    mov %esi, %eax
    shl $4, %rax
    test %rdx, 8(%rdi,%rax)
    jz .Lpop
    mov (%rdi,%rax), %r11d
    cmp $0x60000000, %r11d
    jb .Lleaf
    cmp $0x08000000, %r10
    jae .Lfound
    mov 4(%rdi,%rax), %esi
    test %r11d, %r11d
    js .Lbind
    mov %esi, (%r9,%r10,4)
    mov %r11d, %esi
    and $0x07ffffff, %esi
    inc %r10
    jmp .Lvisit
.Lbind:
    mov %r11d, (%r9,%r10,4)
    inc %r10
    jmp .Lvisit
.Lleaf:
    cmp %ecx, %esi
    je .Lpop
    test %r8d, %r8d
    jz .Lcandidate
    cmp %r8d, %esi
    jne .Lpop
.Lcandidate:
    mov %esi, %r11d
    or $0x80000000, %r11d
    mov %r10, %rax
.Lscan:
    test %rax, %rax
    jz .Lfound
    dec %rax
    cmp %r11d, (%r9,%rax,4)
    jne .Lscan
.Lpop:
    test %r10, %r10
    jz .Labsent
    dec %r10
    mov (%r9,%r10,4), %esi
    test %esi, %esi
    js .Lpop
    jmp .Lvisit
.Lfound:
    mov $1, %eax
    ret
.Labsent:
    xor %eax, %eax
    ret
.size ht_bin_seek,.-ht_bin_seek
.section .note.GNU-stack,"",@progbits
