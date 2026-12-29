/* Only task data. The verified image remains in .ht_start. */
.section .rodata
.balign 8
.global ht_machine_blob
.type ht_machine_blob,@object
ht_machine_blob:
    .incbin HT_MACHINE_DATA
.size ht_machine_blob, .-ht_machine_blob
.section .note.GNU-stack,"",@progbits
