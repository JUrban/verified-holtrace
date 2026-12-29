/* A type operator's byte slice in RDI/RSI and number of live
   operators (including ind) in RDX. Reserve the pinned indices
   regardless of introduction order. Reject primitive names. */
.text
.global ht_opindex
.type ht_opindex,@function
ht_opindex:
    call .Ltoken
    cmp $1,%rax
    je .Lreject
    movabs $0x01626f6f6c,%rcx
    cmp %rcx,%rax
    je .Lreject
    mov $0x0166756e,%ecx
    cmp %rcx,%rax
    je .Lreject
    mov $0x01696e64,%ecx
    cmp %rcx,%rax
    je .Lreject
    movabs $0x0170726f64,%rcx
    cmp %rcx,%rax
    je .Lprod
    mov $0x016e756d,%ecx
    cmp %rcx,%rax
    je .Lnum
    lea 2(%rdx),%rax
    ret
.Lprod:
    mov $1,%eax
    ret
.Lnum:
    mov $2,%eax
    ret
.Lreject:
    xor %eax,%eax
    ret
.Ltoken:
    .incbin "build/tokencode.bin"
.size ht_opindex,.-ht_opindex
.section .note.GNU-stack,"",@progbits
