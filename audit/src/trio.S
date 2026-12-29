/* Type, predicate, witness. The decoder takes three independent counts
   in RCX, R8 and R9. Return absolute slots in R8, RAX and RCX with the
   suffix length in RDX. UINT64_MAX there means reject. */
.text
.global ht_trio
.type ht_trio,@function
ht_trio:
    push %r9
    push %r8
    push %rdx
    lea (%rdi,%rsi),%rax
    push %rax
    call .Lduo+43
    pop %rdi
    mov %rdx,%rsi
    pop %rdx
    pop %rcx
    pop %r8
    cmp $-1,%rsi
    je .Lreject
    sub %rsi,%rdi
    push %rax
    call .Lduo
    pop %r8
    ret
.Lreject:
    mov %rsi,%rdx
    ret
.Lduo:
    .incbin "build/duocode.bin"
.size ht_trio, .-ht_trio
.section .note.GNU-stack,"",@progbits
