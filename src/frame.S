/* Drop-in framing experiments. RAX = opcode or zero, RDI/RSI =
   payload, RCX/RDX = suffix. Preserve the 87-byte linked slot. */
.text
.global ht_record32
.type ht_record32,@function
ht_record32:
    mov %rdi,%rcx
    mov %rsi,%rdx
#ifdef HT_QUAD
.Lfour:
    cmp $4,%rdx
    jb .Lbyte
    /* Up to and including the first nonprintable byte, no carry
       or borrow from a lower byte can affect the decision. */
    mov (%rcx),%eax
    lea 0x01010101(%rax),%esi
    sub $0x20202020,%eax
    or %esi,%eax
    test $0x80808080,%eax
    jnz .Lbyte
    add $4,%rcx
    sub $4,%rdx
    jmp .Lfour
#endif
.Lbyte:
    sub $1,%rdx
    jb .Lbad
    mov (%rcx),%al
    inc %rcx
    sub $32,%al
    cmp $94,%al
    jbe .Lbyte
    cmp $234,%al
    jne .Lbad
    mov %rcx,%rsi
    sub %rdi,%rsi
    sub $2,%rsi
    jb .Lbad
    movzbl (%rdi),%eax
    inc %rdi
    ret
.Lbad:
    xor %eax,%eax
    ret
    .incbin "build/late.bin"
.size ht_record32,.-ht_record32
.section .note.GNU-stack,"",@progbits
