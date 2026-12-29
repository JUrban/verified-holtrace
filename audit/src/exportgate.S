/* Located at byte 14603. Non-name records rejoin the ordinary handler
   at byte 229 with the same arguments and return address. */
.text
.global ht_exportgate
.type ht_exportgate,@function
ht_exportgate:
    cmp $47,%rdx
    jne ht_exportgate-14374
.size ht_exportgate, .-ht_exportgate
.section .note.GNU-stack,"",@progbits
