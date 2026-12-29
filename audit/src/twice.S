/* Compare R8,R9 with the named IDs in typed slots R11,RCX modulo alpha.
   Success continues into the hypothesis path. */
.text
.global ht_twice
.type ht_twice,@function
ht_twice:
    shr $32,%r11
    shr $32,%rcx
    mov (%rsi,%r11,4),%eax
    cmp (%rsi,%r8,4),%eax
    jne .Lno
    mov (%rsi,%rcx,4),%eax
    cmp (%rsi,%r9,4),%eax
    je .Lok
.Lno:
    xor %eax,%eax
    ret
.Lok:
.size ht_twice, .-ht_twice
.section .note.GNU-stack,"",@progbits
