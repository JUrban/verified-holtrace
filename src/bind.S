/* System V AMD64. R8 points to 2^24 initialized chain heads.
   Bits 32..55 of the product are masked by the low 24 capacity bits.
   Keys still match on all 64 bits. Keep capacity fixed for the life of a pool. */
.text
.p2align 5
.global ht_bind
.type ht_bind,@function
ht_bind:
    imul $0x61c88647,%rcx,%rax
    shr $32,%rax
    and $0xffffff,%eax
    and %edx,%eax
    lea (%r8,%rax,8),%r8
    .incbin "build/fastcode.bin"
.size ht_bind, .-ht_bind
.section .note.GNU-stack,"",@progbits
