/* Save the proposed equation and prepare the left parent. */
.text
.global ht_holdclaim
.type ht_holdclaim,@function
ht_holdclaim:
    mov %r8,%r14
    mov %r9,%r15
    mov %r11,%rax
.size ht_holdclaim, .-ht_holdclaim
.section .note.GNU-stack,"",@progbits
