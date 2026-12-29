/* System V AMD64. rq_check(files, nproofs, arena, end, program, fuel).
 * File 0 contains the requests. Files 1..nproofs are in proof order.
 * Zero means reject. Otherwise the result is 1 + the request count.
 *
 * A scalar n is stored as 2*n. A pair at p is stored as p+1.
 * Immutable pairs grow upwards from the arena base to rdi. The operand
 * stack grows downwards from rdx to rsi. Only this routine writes there.
 */
/* The ordinary object retains exactly the proved bytes. An optional
 * diagnostic replay after rejection distinguishes the limiting branch.
 * The launcher never accepts on the result of that replay. */
#ifdef RQ_DIAGNOSTIC
#define rq_check rq_diagnose
#else
#define rq_no_space rq_bad
#define rq_no_ticks rq_bad
#endif
.intel_syntax noprefix
.text
.global rq_check
.type rq_check,@function
rq_check:
    push rbx
    push rbp
    mov r10, r8
    mov rbp, rsi
    shl rsi, 4
    lea r11, [rdi+rsi]
    mov rdi, rdx
    mov rdx, rcx
    xor ebx, ebx
/* Build the lists from the last byte of the last file backwards. */
rq_file:
    mov r8, [r11]
    mov rcx, [r11+8]
    xor eax, eax
rq_byte:
    test rcx, rcx
    jz rq_file_done
    lea rsi, [rdi+16]
    cmp rsi, rdx
    ja rq_no_space
    dec rcx
    movzx esi, byte ptr [r8+rcx]
    add rsi, rsi
    mov [rdi], rsi
    mov [rdi+8], rax
    lea rax, [rdi+1]
    add rdi, 16
    jmp rq_byte
rq_file_done:
    test rbp, rbp
    jz rq_enter
    lea rsi, [rdi+16]
    cmp rsi, rdx
    ja rq_no_space
    mov [rdi], rax
    mov [rdi+8], rbx
    lea rbx, [rdi+1]
    add rdi, 16
    sub r11, 16
    dec rbp
    jmp rq_file
rq_enter:
    lea rsi, [rdi+32]
    cmp rsi, rdx
    ja rq_no_space
    lea rsi, [rdx-32]
    mov qword ptr [rsi], 0
    mov [rsi+8], rax
    mov [rsi+16], rbx
    mov qword ptr [rsi+24], 0
    mov r11d, 6
/* The extra zero at the bottom of the stack allows the same two
 * operand read even at halt. Every fetch consumes one tick. */
rq_fetch:
    test r9, r9
    jz rq_no_ticks
    dec r9
#ifdef HT_SHEET
    cmp r11, 9775
#else
    cmp r11, 9467
#endif
    jae rq_bad
    lea rbp, [rdi+16]
    cmp rbp, rsi
    ja rq_no_space
    lea rbp, [rsi+16]
    cmp rbp, rdx
    ja rq_bad
    movzx ebx, word ptr [r10+r11*8]
    movzx r8d, word ptr [r10+r11*8+2]
    movzx r11d, word ptr [r10+r11*8+4]
    mov rax, [rsi]
    mov rcx, [rsi+8]
rq_dispatch:
    cmp rbx, 0
    je rq_op0
    cmp rbx, 1
    je rq_op1
    cmp rbx, 2
    je rq_op2
    cmp rbx, 3
    je rq_op3
    cmp rbx, 4
    je rq_op4
    cmp rbx, 5
    je rq_op5
    cmp rbx, 7
    je rq_op7
    cmp rbx, 8
    je rq_op8
    cmp rbx, 9
    je rq_op9
    cmp rbx, 10
    je rq_op10
    cmp rbx, 11
    je rq_op11
    cmp rbx, 12
    je rq_op12
    cmp rbx, 13
    je rq_op13
    cmp rbx, 14
    je rq_op14
    cmp rbx, 15
    je rq_op15
    cmp rbx, 16
    je rq_op16
    cmp rbx, 17
    je rq_op17
rq_bad:
    xor eax, eax
rq_exit:
    pop rbp
    pop rbx
    ret

rq_op0:
    /* HALT. Only SOME n can report success. */
    test al, 1
    jz rq_bad
    mov rax, [rax-1]
    test al, 1
    jnz rq_bad
    shr rax, 1
    inc rax
    jmp rq_exit
rq_op1:
    /* PUSH */
    lea rax, [r8+r8]
    sub rsi, 8
    mov [rsi], rax
    jmp rq_fetch
rq_op2:
    /* COPY */
    lea rax, [rsi+r8*8]
    cmp rax, rdx
    jae rq_bad
    mov rax, [rax]
    sub rsi, 8
    mov [rsi], rax
    jmp rq_fetch
rq_op3:
    /* LEFT */
    test al, 1
    jz rq_bad
    mov rax, [rax-1]
    mov [rsi], rax
    jmp rq_fetch
rq_op4:
    /* RIGHT */
    test al, 1
    jz rq_bad
    mov rax, [rax+7]
    mov [rsi], rax
    jmp rq_fetch
rq_op5:
    /* PAIR */
    mov [rdi], rax
    mov [rdi+8], rcx
    lea rax, [rdi+1]
    add rdi, 16
    add rsi, 8
    mov [rsi], rax
    jmp rq_fetch
rq_op6:
    /* Unused. */
    jmp rq_bad
rq_op7:
    /* BRANCH */
    test rax, rax
    cmovnz r11, r8
    add rsi, 8
    jmp rq_fetch
rq_op8:
    /* NODE */
    and rax, 1
    add rax, rax
    mov [rsi], rax
    jmp rq_fetch
rq_op9:
    /* ADD */
    test al, 1
    jnz rq_bad
    test cl, 1
    jnz rq_bad
    add rax, rcx
    jc rq_bad
    add rsi, 8
    mov [rsi], rax
    jmp rq_fetch
rq_op10:
    /* SUB, truncated at zero */
    test al, 1
    jnz rq_bad
    test cl, 1
    jnz rq_bad
    xor ebx, ebx
    sub rax, rcx
    cmovb rax, rbx
    add rsi, 8
    mov [rsi], rax
    jmp rq_fetch
rq_op11:
    /* LESS */
    test al, 1
    jnz rq_bad
    test cl, 1
    jnz rq_bad
    mov ebx, 2
    mov ebp, 0
    cmp rax, rcx
    cmovb rbp, rbx
    add rsi, 8
    mov [rsi], rbp
    jmp rq_fetch
rq_op12:
    /* EQUAL */
    mov rbx, rdi
    jmp rq_compare
rq_op13:
    /* SCALE by 32 */
    test al, 1
    jnz rq_bad
    mov rbx, rax
    shr rbx, 59
    jnz rq_bad
    shl rax, 5
    mov [rsi], rax
    jmp rq_fetch
rq_op14:
    /* FITS64. Every representable scalar already fits. */
    test al, 1
    jnz rq_bad
    mov qword ptr [rsi], 2
    jmp rq_fetch
rq_op15:
    /* CHAR */
    test al, 1
    jnz rq_bad
    and rax, 510
    mov [rsi], rax
    jmp rq_fetch
rq_op16:
    /* CALL */
    add r11, r11
    sub rsi, 8
    mov [rsi], r11
    mov r11, r8
    jmp rq_fetch
rq_op17:
    /* RETURN */
    test cl, 1
    jnz rq_bad
    lea rsi, [rsi+r8*8+8]
    cmp rsi, rdx
    jae rq_bad
    mov [rsi], rax
    mov r11, rcx
    shr r11, 1
    jmp rq_fetch
rq_op18:
    jmp rq_bad

/* Structural equality. Save right children in the free gap, then
 * visit the two left children. Never modify a live pair. */
rq_compare:
    cmp rax, rcx
    je rq_same
    test al, 1
    jz rq_different
    test cl, 1
    jz rq_different
    lea rbp, [rbx+16]
    cmp rbp, rsi
    ja rq_no_space
    mov rbp, [rax+7]
    mov [rbx], rbp
    mov rbp, [rcx+7]
    mov [rbx+8], rbp
    add rbx, 16
    mov rax, [rax-1]
    mov rcx, [rcx-1]
    jmp rq_compare
rq_same:
    cmp rbx, rdi
    je rq_equal
    sub rbx, 16
    mov rax, [rbx]
    mov rcx, [rbx+8]
    jmp rq_compare
rq_equal:
    add rsi, 8
    mov qword ptr [rsi], 2
    jmp rq_fetch
rq_different:
    add rsi, 8
    mov qword ptr [rsi], 0
    jmp rq_fetch
#ifdef RQ_DIAGNOSTIC
rq_no_space:
    mov rax, -1
    jmp rq_exit
rq_no_ticks:
    mov rax, -2
    jmp rq_exit
#endif
.size rq_check,.-rq_check
.section .note.GNU-stack,"",@progbits
