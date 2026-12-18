/* Reject redefinition of any operator, even at a different arity.
   Bijection lookup scans two 32-byte rows per subset and returns
   the matching scheme ID instead. Both paths compare exact bytes. */
#ifdef HT_BIJ_LOOKUP
#define ht_opfresh ht_bijlookup
#endif
.text
.global ht_opfresh
.type ht_opfresh,@function
ht_opfresh:
.Lrow:
    test %rcx,%rcx
    je .Lfresh
    cmp %rsi,8(%rdx)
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
#ifdef HT_BIJ_LOOKUP
    mov 24(%rdx),%rax
    ret
.Lfresh:
    xor %eax,%eax
#else
    xor %eax,%eax
    ret
.Lfresh:
    mov $1,%eax
#endif
    ret
.size ht_opfresh, .-ht_opfresh
.section .note.GNU-stack,"",@progbits
