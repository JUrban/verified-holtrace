/* Stream entry. Copy exactly the A and C records from the original
   proof into a private byte buffer. R14 excludes the appendix.
   R15 is zero for the portable path. A nonzero value enables the
   128-bit AVX probe. Both paths fall through to rq_check. */
.intel_syntax noprefix
.text
.global ht_sheet_start
.type ht_sheet_start,@function
ht_sheet_start:
    mov r10, rbx
    mov r11, [rdi+32]
.Lstart:
    test r14, r14
    jz .Ldone
    movzx eax, byte ptr [r10]
    cmp eax, 65
    je .Lcopy
    cmp eax, 67
    je .Lcopy
.Lskip:
    test r14, r14
    jz .Ldone
    cmp byte ptr [r10], 10
    lea r10, [r10+1]
    je .Lnext
    dec r14
    jmp .Lprobe
.Lcopy:
    test r14, r14
    jz .Ldone
    movzx eax, byte ptr [r10]
    mov [r11], al
    inc r10
    inc r11
    cmp eax, 10
    je .Lnext
    dec r14
    jmp .Lcopy
.Lnext:
    dec r14
    jmp .Lstart
.Ldone:
    jmp .Lfinish

/* We are skipping a record. Look for LF followed by A or C in
   either alignment. Read 17 bytes to decide about 16 boundaries.
   A possible match takes the ordinary single-byte path. */
.Lprobe:
    cmp r14, 17
    jb .Lskip
    test r15, r15
    jz .Lskip
    mov eax, 0x410a410a
    vmovd xmm0, eax
    vpshufd xmm0, xmm0, 0
    mov eax, 0x430a430a
    vmovd xmm1, eax
    vpshufd xmm1, xmm1, 0
    vpcmpeqw xmm2, xmm0, [r10]
    vpcmpeqw xmm3, xmm0, [r10+1]
    vpcmpeqw xmm4, xmm1, [r10]
    vpcmpeqw xmm5, xmm1, [r10+1]
    vpor xmm2, xmm2, xmm3
    vpor xmm4, xmm4, xmm5
    vpor xmm2, xmm2, xmm4
    vptest xmm2, xmm2
    jnz .Lskip
    add r10, 16
    sub r14, 16
    jmp .Lprobe
.Lfinish:
    sub r11, [rdi+32]
    mov [rdi+40], r11
.size ht_sheet_start,.-ht_sheet_start
.section .note.GNU-stack,"",@progbits
