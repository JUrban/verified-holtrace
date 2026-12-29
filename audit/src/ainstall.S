/* A record payload, checked context and scratch as for acheck.
   Reject before publishing if either check or type construction fails. */
.text
.global ht_ainstall
.type ht_ainstall,@function
ht_ainstall:
    call .Lcheck
    test %rax,%rax
    je .Lreject
    call .Ltypes
    test %rax,%rax
    jne .Linsert
.Lreject:
    ret
.Linsert:
    .incbin "build/ainsert.bin"
.Ltypes:
    .incbin "build/atypes.bin"
.Lcheck:
    .incbin "build/acheck.bin"
.size ht_ainstall, .-ht_ainstall
.section .note.GNU-stack,"",@progbits
