/* Extended b operation. Commit once after the whole type is built. */
.text
.global ht_tyextend
.type ht_tyextend,@function
ht_tyextend:
    call .Lresolve
    .incbin "build/tycommit.bin"
.Lresolve:
    .incbin "build/tyresolve.bin"
.size ht_tyextend, .-ht_tyextend
.section .note.GNU-stack,"",@progbits
