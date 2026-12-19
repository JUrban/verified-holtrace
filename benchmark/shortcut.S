/* Experiment only. Leave the fused record reader intact. The call at
   offset 49 reaches the former padding at offset 191. */
#include "src/opaque.h"
.text
.Lbase:
    .org 49,0x90
    call .Lfast
    .org 191,0x90
.Lfast:
#if HT_SHORTCUT >= 4
    cmp $101,%edx
    je .Lhit
    cmp $116,%edx
    jne .Lnormal
    cmpq $1,HT_FRESH(%rbx)
    jb .Lhit
.Lnormal:
    jmp .Lbase+25737
.Lhit:
    /* First write here. Carry distinguishes t at fresh=0 from e. */
    mov %rdx,HT_LAST_TAG(%rbx)
#if HT_SHORTCUT == 4
    jb .Lbase+5990
    /* e falls through to the ordinary dispatcher. */
#else
    jmp .Lbase+14603
#endif
#elif HT_SHORTCUT == 3
    mov %rdx,HT_LAST_TAG(%rbx)
    cmp $101,%edx
    je .Lbase+229
    cmp $116,%edx
    jne .Lnormal
    cmpq $0,HT_FRESH(%rbx)
    je .Lbase+5990
.Lnormal:
    jmp .Lbase+25737
#else
    cmp $101,%edx
#if HT_SHORTCUT == 2
    je .Lordinary
    cmp $116,%edx
    jne .Lnormal
    cmpq $0,HT_FRESH(%rbx)
#endif
    jne .Lnormal
.Lordinary:
    mov %rdx,HT_LAST_TAG(%rbx)
    jmp .Lbase+229
.Lnormal:
    jmp .Lbase+25737
#endif
    .org 229,0x90
.section .note.GNU-stack,"",@progbits
