.section .ht_digits,"a",@progbits
.balign 64
.global ht_digit_data
.type ht_digit_data,@object
ht_digit_data:
.incbin "build/digits.bin"
.size ht_digit_data, .-ht_digit_data
.section .note.GNU-stack,"",@progbits
