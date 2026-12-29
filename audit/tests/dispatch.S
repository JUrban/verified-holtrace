/* The jump after .ht_declarations reaches a test-only callback. */
.section .ht_declarations,"ax",@progbits
.global drive_declarations
.type drive_declarations,@function
drive_declarations:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    jmp declaration_test_other
.size drive_declarations, .-drive_declarations
.section .note.GNU-stack,"",@progbits
