.section .ht_classes,"a",@progbits
.balign 64
.global ht_class_data
.type ht_class_data,@object
ht_class_data:
.incbin "build/digits.bin"
.incbin "build/short.bin"
.size ht_class_data, .-ht_class_data
.section .note.GNU-stack,"",@progbits
