/* Decode two operands against separate counts in RCX and R8. Return
   physical positions in RAX and RCX, suffix length or -1 in RDX. */
.text
.p2align 5
.global ht_duo32
.type ht_duo32,@function
ht_duo32:
    push %r8
    push %rdx
    lea (%rdi,%rsi),%rax
    push %rax
    call .Lslot
    pop %rdi
    mov %rdx,%rsi
    pop %rdx
    pop %rcx
    cmp $-1,%rsi
    je .Lreject
    sub %rsi,%rdi
    push %rax
    call .Lslot
    mov %rax,%rcx
    pop %rax
    ret
.Lreject:
    mov %rsi,%rdx
    ret
.Lslot:
    .incbin "build/slotcode.bin"
.size ht_duo32, .-ht_duo32
.section .note.GNU-stack,"",@progbits
