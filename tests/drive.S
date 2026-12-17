/* Only the .ht_drive section belongs to the verified prefix. */
.section .ht_drive,"ax",@progbits
.global drive_test
.type drive_test,@function
drive_test:
    .incbin "build/rawdrive.bin"
.Ltest_dispatch:
    jmp drive_callback
.size drive_test, .-drive_test
.section .note.GNU-stack,"",@progbits
