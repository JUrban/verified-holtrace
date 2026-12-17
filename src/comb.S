/* Native e payload handler. Arguments as ht_args32, then type records,
   term records, term count (distinct), term capacity and term heads.
   RAX = new or existing term ID (zero on failure), RDX = its type ID. */
.text
.p2align 5
.global ht_comb32
.type ht_comb32,@function
ht_comb32:
    mov 8(%rsp),%rax
    push %rax
    call .Largs
    add $8,%rsp
    cmp $-1,%rdx
    je .Lreject
    mov %rax,%rsi
    mov %rdx,%r11
    mov %rcx,%rdx
    mov %r11,%rcx
    mov 16(%rsp),%rdi
    mov 24(%rsp),%r8
    mov 32(%rsp),%r9
    push %rcx
    mov 56(%rsp),%rax
    push %rax
    mov 56(%rsp),%rax
    push %rax
    call .Lapply
    add $16,%rsp
    pop %rdx
    ret
.Lreject:
    xor %eax,%eax
    ret
.Lapply:
    .incbin "build/applycode.bin"
.Largs:
    .incbin "build/argscode.bin"
.size ht_comb32, .-ht_comb32
.section .note.GNU-stack,"",@progbits
