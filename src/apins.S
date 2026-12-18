/* Compare the two name rows following the A operator. RSI points
   at the abstraction row. RDX is the declaration cursor, RCX its
   remaining row count. The comparison never inspects a body pin. */
.text
.global ht_apins
.type ht_apins,@function
ht_apins:
    cmp $2,%rcx
    jb .Lbad
    mov $2,%ecx
.Lrow:
    mov 8(%rsi),%r10
    cmp %r10,8(%rdx)
    jne .Lbad
    mov (%rsi),%rdi
    mov (%rdx),%r9
.Lchar:
    test %r10,%r10
    je .Lnext
    dec %r10
    movzbq (%rdi,%r10),%r11
    cmp (%r9,%r10),%r11b
    jne .Lbad
    jmp .Lchar
.Lbad:
    xor %eax,%eax
    ret
.Lnext:
    add $16,%rsi
    add $48,%rdx
    dec %rcx
    jne .Lrow
    mov $1,%eax
    ret
.size ht_apins, .-ht_apins
.section .note.GNU-stack,"",@progbits
