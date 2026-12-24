/* Test adapter only. Fall through to a return instead of rq_check.
   The benchmark can also include the original scan from the audit tag. */
#include "../src/sheet.S"
.text
    ret

#ifdef OLD_SCAN
.Lold:
    .incbin OLD_SCAN
    ret
#endif

.intel_syntax noprefix
.global scan_test
.type scan_test,@function
/* const byte *input, size_t length, byte *output, unsigned mode */
scan_test:
    push rbx
    push r14
    push r15
    sub rsp, 48
    mov rbx, rdi
    mov r14, rsi
    mov r15d, ecx
    mov rdi, rsp
    mov [rdi+32], rdx
    mov qword ptr [rdi+40], -1
#ifdef OLD_SCAN
    cmp ecx, 2
    jne .Lnew
    call .Lold
    jmp .Lexit
.Lnew:
#endif
    call ht_sheet_start
.Lexit:
    mov rax, [rsp+40]
    add rsp, 48
    pop r15
    pop r14
    pop rbx
    ret
.size scan_test,.-scan_test
.section .note.GNU-stack,"",@progbits
