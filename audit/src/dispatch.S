/* Append at the ht_drive handler entry. Forward non-declaration
   opcodes, including the final goal check, to the next fragment. */
.text
.global ht_dispatch
.type ht_dispatch,@function
ht_dispatch:
    cmp $101,%rdx
    je .Lcomb
    cmp $102,%rdx
    je .Labs
    cmp $100,%rdx
    je .Lvar
    cmp $99,%rdx
    je .Lconst
    cmp $98,%rdx
    je .Ltycon
    cmp $97,%rdx
    je .Ltyvar
    jmp .Lother
.Lcomb:
    .incbin "build/wrape.bin"
.Labs:
    .incbin "build/wrapf.bin"
.Lvar:
    .incbin "build/wrapd.bin"
.Lconst:
    .incbin "build/wrapc.bin"
.Ltycon:
    .incbin "build/wrapb.bin"
.Ltyvar:
    .incbin "build/wrapa.bin"
.Lother:
.size ht_dispatch, .-ht_dispatch
.section .note.GNU-stack,"",@progbits
