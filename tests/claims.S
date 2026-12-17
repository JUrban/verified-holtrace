.section .ht_claims,"ax",@progbits
.global drive_claims
.type drive_claims,@function
drive_claims:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    jmp validate
.size drive_claims, .-drive_claims
.section .note.GNU-stack,"",@progbits
