/* A term declaration handler followed by the slot update. Same arguments
   as ht_comb32 or ht_abs32, plus the capacity of the term slot array.
   Return distinct term count on success, zero on failure. */
#ifdef HT_ABS
#define ROUTINE ht_extend_abs
#define PAYLOAD "build/abscode.bin"
#else
#define ROUTINE ht_extend_comb
#define PAYLOAD "build/combcode.bin"
#endif
.text
.p2align 5
.global ROUTINE
.type ROUTINE,@function
ROUTINE:
    cmp 56(%rsp),%r9
    jae .Lreject
    push %r9
    .rept 6
    mov 56(%rsp),%rax
    push %rax
    .endr
    call .Ldeclare
    .incbin "build/finishcode.bin"
.Lreject:
    xor %eax,%eax
    ret
.Ldeclare:
    .incbin PAYLOAD
.size ROUTINE, .-ROUTINE
.section .note.GNU-stack,"",@progbits
