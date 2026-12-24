/* Validate the A payload and all three introduced names before
   installing anything. Register interface as in ajoin.S. */
.text
.global ht_acheck
.type ht_acheck,@function
ht_acheck:
    call .Lpayload
    test %rax,%rax
    jne .Lnames
    ret
.Lnames:
    .incbin "build/anames.bin"
.Lpayload:
    .incbin "build/ajoin.bin"
.size ht_acheck, .-ht_acheck
.section .note.GNU-stack,"",@progbits
