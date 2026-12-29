/* RAX starts at the Bool ID, also in R15. R11 is the new index.
   Each iteration adds one arrow to the previous canonical stamp. */
.text
.global ht_tystamp
.type ht_tystamp,@function
ht_tystamp:
.Lnext:
    test %r11,%r11
    je .Lexit
    dec %r11
    mov %r15,%rcx
    call .Lfun
    test %rax,%rax
    jne .Lnext
.Lexit:
    ret
.Lfun:
    .incbin "build/tyfun.bin"
.size ht_tystamp, .-ht_tystamp
.section .note.GNU-stack,"",@progbits
