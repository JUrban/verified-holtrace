/* Continuation of rq_check. The byte proof starts in rq_check with
   this return address on the stack. RAX = 0 rejects. Only a positive
   count code may enter the streamed proof checker. */
.intel_syntax noprefix
.text
.global ht_scale_relay
.type ht_scale_relay,@function
ht_scale_relay:
    test rax, rax
    jz 1f
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    mov r12, rax
    /* The original image starts 64 bytes after this routine begins.
       Its entry is 515 bytes into that image. Relative to offset 22
       the jump displacement is 64 + 515 - 22 = 557. */
    .byte 0xe9
    .long 557
1:  ret
.size ht_scale_relay,.-ht_scale_relay
.section .note.GNU-stack,"",@progbits
