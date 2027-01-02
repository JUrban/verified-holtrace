/* Build one instance, left child first. The caller supplies live
   pattern ECX or resumes with a checked value (bit 31 set). Zero
   rejects. A pair p:t asks the caller to match p against t in the
   current book before resuming with t. A single ID is a result.
   RDI nodes, RSI node types, RDX book, R8 cursors, R9 frame base.
   R10 depth. Frames are (pattern | flags, completed left child).
   Bits 31, 30 and 29 are persistent, ready and abstraction. */
.text
.p2align 5
.globl ht_bin_build
.type ht_bin_build,@function
ht_bin_build:
    push %r12
    push %r13
    push %r14
    test %ecx, %ecx
    js .Lresume
    xor %r10d, %r10d
.Lvisit:
    mov %ecx, %eax
    shl $4, %rax
    mov (%rdx), %r11
    test %r11, 8(%rdi,%rax)
    jz .Lsame
.Lactive:
    mov (%rdi,%rax), %r12d
    cmp $0x60000000, %r12d
    jb .Lvar

    mov 48(%r8), %r11d
    test %r11d, %r11d
    jz .Lrefill
    mov 40(%r8), %rax
.Lhint:
    dec %r11d
    mov %r11d, 48(%r8)
    mov %rax, %r13
    shr $2, %r13
    mov %r13, 40(%r8)
    test $2, %al
    jnz .Lref

    cmp $0x08000000, %r10
    jae .Lbad
    shl $31, %eax
    or %ecx, %eax
    test %r12d, %r12d
    js .Labs
    and $0x07ffffff, %r12d
    mov %r12d, %r13d
    shl $4, %r13
    mov (%rdx), %r11
    test %r11, 8(%rdi,%r13)
    jnz .Lleft
    or $0x40000000, %eax
    mov %eax, (%r9,%r10,8)
    mov %r12d, 4(%r9,%r10,8)
    inc %r10
    shl $4, %rcx
    mov 4(%rdi,%rcx), %ecx
    jmp .Lvisit
.Lleft:
    mov %eax, (%r9,%r10,8)
    inc %r10
    mov %r12d, %ecx
    mov %r13, %rax
    jmp .Lactive

.Lresume:
    mov 52(%r8), %r10d
    mov %ecx, %eax
    and $0x7fffffff, %eax
    jmp .Lpop
.Lsame:
    mov %ecx, %eax
.Lpop:
    test %r10, %r10
    jz .Lret
    dec %r10
    mov (%r9,%r10,8), %r11d
    mov %r11d, %ecx
    and $0x07ffffff, %ecx
    test $0x40000000, %r11d
    jnz .Lready
    or $0x40000000, %r11d
    mov %r11d, (%r9,%r10,8)
    mov %eax, 4(%r9,%r10,8)
    inc %r10
    shl $4, %rcx
    mov 4(%rdi,%rcx), %ecx
    jmp .Lvisit

.Lready:
    mov 4(%r9,%r10,8), %r12d
    test %r11d, %r11d
    js .Lperm
    mov (%r8), %r13d
    cmp $0x003fffc0, %r13d
    jae .Lbad
    incl (%r8)
.Lmake:
    mov (%rsi,%rcx,4), %r14d
    mov %r14d, (%rsi,%r13,4)
    mov %r13d, %r14d
    shl $4, %r14
    mov %eax, 4(%rdi,%r14)
    shl $4, %rax
    mov 8(%rdi,%rax), %rax
    test $0x20000000, %r11d
    jnz .Lclose
    mov %r12d, %ecx
    shl $4, %rcx
    or 8(%rdi,%rcx), %rax
    or $0x60000000, %r12d
.Lwrite:
    mov %r12d, (%rdi,%r14)
    mov %rax, 8(%rdi,%r14)
    mov %r13d, %eax
    jmp .Lpop
.Lclose:
    shl $4, %rcx
    mov 8(%rdi,%rcx), %rcx
    or 8(%rdx), %rcx
    and %rcx, %rax
    or $0x80000000, %r12d
    jmp .Lwrite
.Lperm:
    cmp $0x00400000, %eax
    jb .Lbad
    cmp $0x00400000, %r12d
    jb .Lbad
    mov 4(%r8), %r13d
    cmp $0x07ffffc0, %r13d
    jae .Lbad
    incl 4(%r8)
    jmp .Lmake

.Labs:
    mov 32(%rdx), %r11d
    cmp $16384, %r11d
    jae .Lbad
    and $0x07ffffff, %r12d
    mov %r12d, 64(%rdx,%r11,4)
    inc %r11d
    mov %r11d, 32(%rdx)
    mov %r12d, %r11d
    shl $4, %r11
    mov 8(%rdi,%r11), %r11
    or %r11, 16(%rdx)
    or $0x60000000, %eax
    mov %eax, (%r9,%r10,8)
    mov %r12d, 4(%r9,%r10,8)
    inc %r10
    shl $4, %rcx
    mov 4(%rdi,%rcx), %ecx
    jmp .Lvisit

.Lvar:
    shr $29, %r12d
    cmp $1, %r12d
    jne .Lbad
    mov 24(%rdx), %eax
    cmp %eax, 327744(%rdx,%rcx,8)
    jne .Lfix
    mov 327748(%rdx,%rcx,8), %eax
    jmp .Lpop
.Lfix:
    mov %ecx, %eax
    jmp .Lrequest

.Lrefill:
    mov 24(%r8), %r11
    cmp 32(%r8), %r11
    jae .Lbad
    mov (%r11), %rax
    add $8, %r11
    mov %r11, 24(%r8)
    mov $32, %r11d
    jmp .Lhint
.Lref:
    mov 8(%r8), %r11
    cmp 16(%r8), %r11
    jae .Lbad
    mov (%r11), %eax
    add $4, %r11
    mov %r11, 8(%r8)
    test %eax, %eax
    jz .Lbad
    cmp (%r8), %eax
    jb .Ltype
    cmp $0x00400000, %eax
    jb .Lbad
    cmp 4(%r8), %eax
    jae .Lbad
.Ltype:
    mov (%rsi,%rcx,4), %r11d
    cmp %r11d, (%rsi,%rax,4)
    jne .Lbad
.Lrequest:
    mov %r10d, 52(%r8)
    shl $32, %rcx
    or %rcx, %rax
    jmp .Lret
.Lbad:
    xor %eax, %eax
.Lret:
    pop %r14
    pop %r13
    pop %r12
    ret
.size ht_bin_build,.-ht_bin_build
.section .note.GNU-stack,"",@progbits
