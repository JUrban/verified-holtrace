/* The first non-printable byte sets a top bit in the classifier.
   Earlier printable bytes cannot propagate a carry or borrow.
   Keep the final partial word on the byte path. */
.text
.global ht_record32
.type ht_record32,@function
ht_record32:
    mov %rdi,%rcx
    mov %rsi,%rdx
.Lwide:
    cmp $SPAN,%rdx
    jb .Lbyte
#if SPAN == 8
    mov (%rcx),%rsi
    movabs $0x0101010101010101,%rax
    movabs $0x2020202020202020,%r8
    add %rsi,%rax
    sub %r8,%rsi
    or %rsi,%rax
    movabs $0x8080808080808080,%r8
    and %r8,%rax
#elif SPAN == 4
    mov (%rcx),%eax
    lea 0x01010101(%rax),%esi
    sub $0x20202020,%eax
    or %esi,%eax
    and $0x80808080,%eax
#else
#error "expected four or eight bytes"
#endif
    jne .Lhit
    add $SPAN,%rcx
    sub $SPAN,%rdx
    jmp .Lwide
.Lhit:
    bsf %rax,%rax
    shr $3,%eax
    cmpb $10,(%rcx,%rax)
    jne .Lbad
    inc %rax
    add %rax,%rcx
    sub %rax,%rdx
    jmp .Lend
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
.Lend:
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
    .org 144,0x90
.size ht_record32,.-ht_record32
.section .note.GNU-stack,"",@progbits
