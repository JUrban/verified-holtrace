/* Native f payload. Same ABI as ht_comb32. The type record must be
   Fun(binder type,body type) and the first term must have tag Var. */
.text
.p2align 5
.global ht_abs32
.type ht_abs32,@function
ht_abs32:
    mov 8(%rsp),%rax
    push %rax
    call .Largs
    add $8,%rsp
    cmp $-1,%rdx
    je .Lreject

    mov %eax,%edi
    shl $31,%rdi
    mov %ecx,%esi
    add %rsi,%rdi
    movabs $0x8000000000000000,%r8
    add %r8,%rdi
    lea -2(%rdx,%rdx),%rsi
    mov 16(%rsp),%r9
    cmp (%r9,%rsi,8),%rdi
    jne .Lreject

    shr $32,%rax
    mov 24(%rsp),%rdi
    lea -2(%rax,%rax),%rsi
    mov (%rdi,%rsi,8),%r8
    shr $62,%r8
    jne .Lreject

    shr $32,%rcx
    shl $31,%rax
    add %rax,%rcx
    movabs $0xc000000000000000,%r8
    add %r8,%rcx
    mov 32(%rsp),%rsi
    mov 48(%rsp),%r8
    push %rdx
    mov 48(%rsp),%rdx
    call .Lbind
    pop %rdx
    ret
.Lreject:
    xor %eax,%eax
    ret
.Lbind:
    .incbin "build/bindcode.bin"
.Largs:
    .incbin "build/argscode.bin"
.size ht_abs32, .-ht_abs32
.section .note.GNU-stack,"",@progbits
