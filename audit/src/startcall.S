/* The wrapper saves the same three System V registers as inference.S.
   The machine call starts at the instruction following the 515 bytes. */
.text
.global ht_cached
.type ht_cached,@function
ht_cached:
    push %rbp
    push %r14
    push %r15
    call ht_startup
    pop %r15
    pop %r14
    pop %rbp
    ret
.size ht_cached, .-ht_cached

.section .ht_start,"ax",@progbits
.balign 64
.global ht_class_data
.type ht_class_data,@object
ht_class_data:
    .incbin "build/digits.bin"
    .incbin "build/short.bin"
.size ht_class_data, .-ht_class_data
    .ascii "ind"
.global ht_startup
.type ht_startup,@function
ht_startup:
    .incbin "build/startup.bin"
.global ht_inference
.type ht_inference,@function
ht_inference:
#ifndef HT_START_CORE
#define HT_START_CORE "build/typed-compact.bin"
#endif
    .incbin HT_START_CORE
.size ht_inference, .-ht_inference
.size ht_startup, .-ht_startup
.section .note.GNU-stack,"",@progbits
