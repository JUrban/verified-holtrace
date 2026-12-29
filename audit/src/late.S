/* The record reader ends at drive + 191. Keep the final 38 bytes
   inside that slot. Carry identifies an ordinary claim on the hit
   path and survives the store of the current opcode. */
#include "opaque.h"
.text
.global ht_late
.type ht_late,@function
ht_late:
.Lhere:
.set .Lbase, .Lhere-191
    cmp $101,%edx
    je .Lhit
    cmp $116,%edx
    jne .Lnormal
    cmpq $1,HT_FRESH(%rbx)
    jb .Lhit
.Lnormal:
    jmp .Lbase+25737
.Lhit:
    mov %rdx,HT_LAST_TAG(%rbx)
    jb .Lbase+5990
    /* e continues at drive + 229. */
.size ht_late,.-ht_late
.section .note.GNU-stack,"",@progbits
