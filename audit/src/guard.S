/* Prefix a validator body. The encoded JNE skips exactly that body.
   Both the opcode and displacement are checked against the proof. */
#include "claims.h"
.text
    cmpq $OPCODE,HT_WAIT(%rdi)
    .byte 0x0f,0x85
    .long BODY_BYTES
.section .note.GNU-stack,"",@progbits
