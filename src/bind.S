/* System V AMD64. R8 points to 2^24 initialized chain heads.
   The high 24 bits of the low product choose a bucket, never identity. */
.text
.p2align 5
.global ht_bind
.type ht_bind,@function
ht_bind:
    movabs $0x9e3779b97f4a7c15,%rax
    imul %rcx,%rax
    shr $40,%rax
    lea (%r8,%rax,8),%r8
    .incbin "build/fastcode.bin"
.size ht_bind, .-ht_bind
.section .note.GNU-stack,"",@progbits
