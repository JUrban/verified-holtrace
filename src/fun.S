/* Type constructor after arity two. Decode the two references and insist
   on an exact "fun" trailer. RAX = packed type key, or -1 on failure. */
.text
.global ht_fun32
.type ht_fun32,@function
ht_fun32:
    lea (%rdi,%rsi),%r10
    push %r10
    call .Lpair
    pop %rdi
    cmp $3,%rdx
    jne .Lbad
    shl $31,%rax
    add %rcx,%rax
    movabs $0x8000000000000000,%r8
    add %rax,%r8
    sub $3,%rdi
    mov $3,%esi
    call .Ltoken
    cmp $0x166756e,%rax
    jne .Lbad
    mov %r8,%rax
    ret
.Lbad:
    mov $-1,%rax
    ret
.Ltoken:
    .incbin "build/tokencode.bin"
.Lpair:
    .incbin "build/paircode.bin"
.size ht_fun32, .-ht_fun32
.section .note.GNU-stack,"",@progbits
