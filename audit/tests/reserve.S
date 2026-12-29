/* Test only. Run the exact builder without either proof stage. */
.intel_syntax noprefix
.text
.global exercise_reserve
.type exercise_reserve,@function
exercise_reserve:
    push rbp
    push r12
    push r13
    mov rbp,rsi
    mov r13,rdi
    mov r12,rdx
    mov rax,rcx
    .incbin "build/reserve.bin"
    cmp r12,rdx
    jne .Lbad
    cmp r13,rdi
    jne .Lbad
    cmp rax,rcx
    jne .Lbad
    mov eax,1
    jmp .Lexit
.Lbad:
    xor eax,eax
.Lexit:
    pop r13
    pop r12
    pop rbp
    ret
.size exercise_reserve,.-exercise_reserve
.section .note.GNU-stack,"",@progbits
