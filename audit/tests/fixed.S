/* End the checked code prefix at the unverified claim observer. */
.section .ht_fixed,"ax",@progbits
.global drive_fixed
.type drive_fixed,@function
drive_fixed:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawsub.bin"
    jmp fixed_test_other
.size drive_fixed, .-drive_fixed
.section .note.GNU-stack,"",@progbits
