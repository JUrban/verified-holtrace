/* Save the left parent equation and prepare the right parent. */
.text
.global ht_holdleft
.type ht_holdleft,@function
ht_holdleft:
    mov %r8,%rbp
    mov %r9,%r11
    mov %rcx,%rax
.size ht_holdleft, .-ht_holdleft
.section .note.GNU-stack,"",@progbits
