/* Internal continuation of a term declaration handler.
   RAX = term ID or zero, RDX = type ID on success.
   RDI = term reference array, RSI = length, RCX = capacity,
   R8 = old dictionary size. Return the new dictionary size, or zero. */
.text
.p2align 5
.global ht_emit
.type ht_emit,@function
ht_emit:
    cmp %rcx,%rsi
    jae .Lbad
    test %rax,%rax
    je .Lbad
    mov %rax,%r9
    shl $32,%r9
    or %rdx,%r9
    mov %r9,(%rdi,%rsi,8)
    cmp %r8,%rax
    cmovb %r8,%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_emit, .-ht_emit
.section .note.GNU-stack,"",@progbits
