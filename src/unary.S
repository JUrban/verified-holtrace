/* Reject unsupported validation calls. No C callback. */
.section .ht_unary,"ax",@progbits
.global ht_unary
.type ht_unary,@function
ht_unary:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    .incbin "build/rawtarget.bin"
    .incbin "build/rawassume.bin"
    .incbin "build/rawrb.bin"
    .incbin "build/rawdeny.bin"
.size ht_unary, .-ht_unary
.section .note.GNU-stack,"",@progbits
