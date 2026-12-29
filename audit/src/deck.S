/* Build the VM's views of the appendix and the comparison vectors.
   RDI points to a goals descriptor followed by 6+n writable ones and
   scratch space for the declaration scan. RBP points to the engine's
   original descriptor block. No second vector directory is an input.
   The first instruction following this routine is ht_sheet_start. */
.intel_syntax noprefix
.text
.global ht_deck_start
.type ht_deck_start,@function
ht_deck_start:
    mov rax, rbx
    xor esi, esi
    test r14, r14
    jz .Ledge
    lea rax, [rbx+r14-1]
    mov rsi, r12
    sub rsi, r14
    inc rsi
.Ledge:
    mov [rdi+16], rax
    mov [rdi+24], rsi
    /* Goal, eta, choice and infinity. Vector lengths count halfwords. */
.macro view src, dst
    mov rax, [rbp+\src]
    mov [rdi+\dst], rax
    mov rax, [rbp+\src+8]
    add rax, rax
    mov [rdi+\dst+8], rax
.endm
    view 0,48
    view 32,64
    view 48,80
    view 64,96
    mov r10, [rbp+80]
    lea r11, [rdi+112]
    mov rsi, [rbp+88]
    add rsi, 6
    mov rax, rsi
    shl rax, 4
    lea rax, [rdi+rax+16]
    mov [rdi+32], rax
.Lvectors:
    cmp r11, [rdi+32]
    je .Lready
    mov rax, [r10]
    mov [r11], rax
    mov rax, [r10+8]
    add rax, rax
    mov [r11+8], rax
    add r10, 16
    add r11, 16
    jmp .Lvectors
.Lready:
.size ht_deck_start,.-ht_deck_start
.section .note.GNU-stack,"",@progbits
