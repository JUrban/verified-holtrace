/* System V AMD64. Inputs: type records, two already resolved references
   (term ID high, type ID low), declared result type ID.
   Return the packed Comb key for a well-typed application, or zero. */
.text
.p2align 5
.global ht_app
.type ht_app,@function
ht_app:
    mov %esi,%eax
    lea -2(%rax,%rax),%rax
    mov %edx,%r8d
    movabs $0x8000000000000000,%r9
    shl $31,%r8
    add %r9,%rcx
    add %rcx,%r8
    cmp (%rdi,%rax,8),%r8
    jne .Lbad
    shr $32,%rsi
    shr $32,%rdx
    shl $31,%rsi
    lea (%rsi,%rdx),%rax
    add %r9,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_app, .-ht_app
.section .note.GNU-stack,"",@progbits
