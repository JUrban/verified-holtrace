.section .ht_table,"a",@progbits
.balign 64
.global ht_table_data
.type ht_table_data,@object
ht_table_data:
.incbin "build/table.bin"
.size ht_table_data, .-ht_table_data
.section .note.GNU-stack,"",@progbits
