/* Two consecutive references into the same arena. The register extension
   returns RAX and RCX with RDX the suffix length, or RDX=-1 on failure. */
.text
.p2align 5
.global ht_pair32
.type ht_pair32,@function
ht_pair32:
    push %r8
    push %rcx
    push %rdx
    lea (%rdi,%rsi),%rax
    push %rax
    call .Lfetch
    pop %rdi
    mov %rdx,%rsi
    pop %rdx
    pop %rcx
    pop %r8
    cmp $-1,%rsi
    je .Lreject
    sub %rsi,%rdi
    push %rax
    call .Lfetch
    mov %rax,%rcx
    pop %rax
    ret
.Lreject:
    mov %rsi,%rdx
    ret
.Lfetch:
    .incbin "build/fetchcode.bin"
.size ht_pair32, .-ht_pair32
.section .note.GNU-stack,"",@progbits
