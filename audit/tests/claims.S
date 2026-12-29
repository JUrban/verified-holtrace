.section .ht_claims,"ax",@progbits
.global drive_claims
.type drive_claims,@function
drive_claims:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    jmp validate
.size drive_claims, .-drive_claims
.section .note.GNU-stack,"",@progbits

/* Same fixtures, but the assembly target check now owns EOF. */
.section .ht_target,"ax",@progbits
.global drive_target
.type drive_target,@function
drive_target:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    .incbin "build/rawtarget.bin"
    jmp validate
.size drive_target, .-drive_target

.section .ht_assume,"ax",@progbits
.global drive_assume
.type drive_assume,@function
drive_assume:
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    .incbin "build/rawtarget.bin"
    .incbin "build/rawassume.bin"
    jmp validate
.size drive_assume, .-drive_assume

.macro unary_prefix
    .incbin "build/rawdrive.bin"
    .incbin "build/dispatch.bin"
    .incbin "build/rawfixed.bin"
    .incbin "build/rawclaims.bin"
    .incbin "build/rawtarget.bin"
    .incbin "build/rawassume.bin"
    .incbin "build/rawrb.bin"
.endm
.section .ht_rb,"ax",@progbits
.global drive_rb
.type drive_rb,@function
drive_rb:
    unary_prefix
    jmp validate
.size drive_rb, .-drive_rb
