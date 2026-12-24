/* Stream entry. Copy exactly the A and C records from the original
   proof into a private byte buffer. R14 excludes the appendix.
   Descriptor 2 initially needs only a destination pointer. The next
   instruction after this block is the first byte of rq_check. */
.intel_syntax noprefix
.text
.global ht_sheet_start
.type ht_sheet_start,@function
ht_sheet_start:
    mov r10, rbx
    mov r15, [rdi+32]
    mov r11, r15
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
    jmp .Lskip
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
    sub r11, r15
    mov [rdi+40], r11
.size ht_sheet_start,.-ht_sheet_start
.section .note.GNU-stack,"",@progbits
