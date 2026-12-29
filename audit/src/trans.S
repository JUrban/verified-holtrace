/* The parent equalities have sides (RBP,R11) and (R8,R9).
   The conclusion has sides (R14,R15). Compare projected keys. */
.text
.global ht_trans
.type ht_trans,@function
ht_trans:
    mov (%rsi,%r11,4),%eax
    cmp (%rsi,%r8,4),%eax
    jne .Lno
    mov (%rsi,%rbp,4),%eax
    cmp (%rsi,%r14,4),%eax
    jne .Lno
    mov (%rsi,%r9,4),%eax
    cmp (%rsi,%r15,4),%eax
    je .Lok
.Lno:
    xor %eax,%eax
    ret
.Lok:
.size ht_trans, .-ht_trans
.section .note.GNU-stack,"",@progbits
