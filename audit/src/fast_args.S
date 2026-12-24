/* Resolve a type and two terms in sequence. The term slot base is at
   entry RSP+8. The result convention is identical to args.S. */
.text
.global ht_args32
.type ht_args32,@function
ht_args32:
    push %r9
    movabs $0x800000000000000,%r9
.Ltype:
    call .Lnext
    jc .Lnone
.Lterms:
    push %rax
    mov 8(%rsp),%rcx
    mov 24(%rsp),%r8
    call .Lnext
    jc .Lfirst
    push %rax
    mov 16(%rsp),%rcx
    call .Lnext
    jc .Lsecond
    test %rsi,%rsi
    jne .Lsecond
    mov %rax,%rcx
    pop %rax
    pop %rdx
    pop %r9
    ret
.Lsecond:
    pop %rax
.Lfirst:
    pop %rax
.Lnone:
    pop %r9
    mov $-1,%rdx
    ret
.Lnext:
    .incbin "build/operand.bin"
    .incbin "build/octets-4.bin"
.size ht_args32,.-ht_args32
.section .note.GNU-stack,"",@progbits
