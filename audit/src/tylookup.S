/* Type-operator lookup. RDI/RSI name, RDX first live row (newest),
   RCX row count, R8 arity. Each row has a name slice, arity, stamp ID.
   Return a canonical stamp ID in RAX, zero for an unknown operator. */
.text
.global ht_tylookup
.type ht_tylookup,@function
ht_tylookup:
.Lrow:
    test %rcx,%rcx
    je .Lbad
    cmp %rsi,8(%rdx)
    jne .Llater
    cmp %r8,16(%rdx)
    jne .Llater
    mov (%rdx),%r9
    mov %rsi,%r10
.Lchar:
    test %r10,%r10
    je .Lfound
    dec %r10
    movzbq (%rdi,%r10),%r11
    cmp (%r9,%r10),%r11b
    jne .Llater
    jmp .Lchar
.Llater:
    add $32,%rdx
    dec %rcx
    jmp .Lrow
.Lfound:
    mov 24(%rdx),%rax
    ret
.Lbad:
    xor %eax,%eax
    ret
.size ht_tylookup, .-ht_tylookup
.section .note.GNU-stack,"",@progbits
