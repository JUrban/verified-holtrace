/* Type arity is an unsigned magnitude, never a relative or short slot.
   The absolute index reader gives the same number for a digit prefix.
   RCX is scratch capacity in argument words. Check arities against
   both this budget and the remaining input length. */
.text
.global ht_tyarity
.type ht_tyarity,@function
ht_tyarity:
    test %rsi,%rsi
    je .Lbad
    movzbq (%rdi),%rax
    movzbq (%rdx,%rax),%rax
    cmp $32,%rax
    je .Lbad
    inc %rcx
    call .Lslot
    cmp %rax,%rdx
    jb .Lbad
    ret
.Lbad:
    mov $-1,%rdx
    ret
.Lslot:
    .incbin "build/slotcode.bin"
.size ht_tyarity, .-ht_tyarity
.section .note.GNU-stack,"",@progbits
