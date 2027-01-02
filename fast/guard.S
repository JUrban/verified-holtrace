/* Prefix of ht_bin_comb. RCX = function, R8 = argument with persistence
   flag, R9 = nursery end | (persistent end << 32). RDI, RSI and RDX are
   the same three bases as in apply.S. The caller advances a count only
   on success. The prefix falls directly into ht_bin_apply. */
.text
.p2align 5
.globl ht_bin_comb
.type ht_bin_comb,@function
ht_bin_comb:
    mov %r9, %r10
    shr $32, %r10
    test %r8d, %r8d
    jns .Ltemporary
    and $0x7fffffff, %r8d
    mov %r10d, %r9d
    cmp $134217664, %r9d
    jae .Lreject
    cmp $4194304, %ecx
    jb .Lreject
    cmp %r9d, %ecx
    jae .Lreject
    cmp $4194304, %r8d
    jb .Lreject
    cmp %r9d, %r8d
    jb .Lapply
.Lreject:
    xor %eax, %eax
    ret
.Ltemporary:
    mov %r9d, %r9d
    cmp $4194240, %r9d
    jae .Lreject
    test %ecx, %ecx
    jz .Lreject
    test %r8d, %r8d
    jz .Lreject
    mov %r9d, %eax
    cmp $4194304, %ecx
    cmovae %r10d, %eax
    cmp %eax, %ecx
    jae .Lreject
    cmp $4194304, %r8d
    cmovb %r9d, %r10d
    cmp %r10d, %r8d
    jae .Lreject
.Lapply:
.size ht_bin_comb,.-ht_bin_comb
.section .note.GNU-stack,"",@progbits
