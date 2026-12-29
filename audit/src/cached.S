/* Keep the original three-rule executable as a separate proof target. */
.section .ht_cached,"ax",@progbits
.global ht_cached
.type ht_cached,@function
ht_cached:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    .incbin "build/rawtarget.bin"
    .incbin "build/rawprecache.bin"
    .incbin "build/rawrefl.bin"
    .incbin "build/rawassume.bin"
    .incbin "build/rawrb.bin"
    .incbin "build/rawdeny.bin"
.size ht_cached, .-ht_cached
.section .note.GNU-stack,"",@progbits
