/* Service a free leaf. Inputs match the general walk: RDI nodes,
   RSI node types, RDX and RCX marked IDs, R8 path, R9 position.
   Two pointers precede the path: scratch at -16 and the book at -8.
   Keep the outer binders separate from the fast walk's capture list. */
.text
.p2align 5
.globl ht_bin_leaf
.type ht_bin_leaf,@function
ht_bin_leaf:
    and $0x07ffffff, %edx
    and $0x07ffffff, %ecx
    push %rdi
    push %rsi
    push %r8
    push %rdx
    push %rcx
    mov %ecx, %esi
    mov %r9, %rcx
    mov -16(%r8), %rdx
    call .Lexclude
    test %rax, %rax
    jz .Lreturn
    mov 16(%rsp), %rax
    mov -8(%rax), %rdx
    mov -16(%rax), %r9
    mov 32(%rsp), %rdi
    mov 24(%rsp), %rsi
    mov 8(%rsp), %rcx
    mov (%rsp), %r8
    call .Lmatch
    cmp $2, %eax
    jne .Lreturn
    /* Retry is inconclusive. Require an actual assignment and compare
       its value against this occurrence up to binder names. */
    mov 16(%rsp), %rax
    mov -8(%rax), %r11
    mov 8(%rsp), %rcx
    mov 24(%r11), %edx
    cmp %edx, 327744(%r11,%rcx,8)
    jne .Lbad
    mov 327748(%r11,%rcx,8), %edx
    mov -16(%rax), %r8
    mov 32(%rsp), %rdi
    mov 24(%rsp), %rsi
    mov (%rsp), %rcx
    call .Lalpha
.Lreturn:
    add $40, %rsp
    ret
.Lbad:
    xor %eax, %eax
    jmp .Lreturn
.size ht_bin_leaf,.-ht_bin_leaf
.Lexclude:
    .incbin "build/bin_exclude.bin"
.Lmatch:
    .incbin "build/bin_match.bin"
.Lalpha:
    .incbin "build/bin_alpha.bin"
.section .note.GNU-stack,"",@progbits
