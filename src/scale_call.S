/* C ABI adapter. The proved call starts at ht_deck_start for the new
   streaming path and at rq_check for the older paths, with the
   address of ht_reserve (or ht_scale_relay) on the stack, followed by .Ldone. */
.intel_syntax noprefix
.section .ht_scale,"ax",@progbits
.balign 64
.global ht_scale_call
.type ht_scale_call,@function
ht_scale_call:
#ifdef HT_LARGE_STACK
    /* As in startcall.S, supply a private stack for this one call. */
#ifndef HT_PROFILE_IMAGE
    .pushsection .bss
    .balign 4096
#ifndef HT_STACK_BYTES
#define HT_STACK_BYTES 4194304
#endif
    .skip HT_STACK_BYTES
#ifdef HT_STACK_ARCHIVE
    .global ht_work_end
ht_work_end:
#endif
.Lwork_end:
    .popsection
#endif
    mov r11, rsp
#ifdef HT_PROFILE_IMAGE
    lea rsp, [rip + ht_work_end]
#else
    lea rsp, [rip + .Lwork_end]
#endif
    push r11
#endif
    push rbp
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi                 /* raw proof */
    mov r12, rsi                 /* proof length */
    mov r13, rdx                 /* backend context */
#ifdef HT_RESERVE
    mov rbp, r8                  /* immutable descriptors */
#endif
    mov rdi, [rcx]
    mov rsi, [rcx+8]
    mov rdx, [rcx+16]
    mov r8, [rcx+32]
    mov r9, [rcx+40]
#ifdef HT_SHEET
    mov r15, [rcx+56]            /* allow 128-bit AVX probe */
    mov r14, [rcx+48]            /* original length, excluding appendix */
#endif
    mov rcx, [rcx+24]
    call .Lbegin
.Ldone:
    /* Return the verdict and count code as a two-word struct. */
    mov rdx, r12
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
#ifdef HT_LARGE_STACK
    mov rsp, [rsp]
#endif
    ret
.size ht_scale_call,.-ht_scale_call

    /* Align the first byte of the published image to a cache line. */
.balign 64
#ifdef HT_RESERVE
.fill 35,1,0x90
#else
.fill 59,1,0x90
#endif
.Lbegin:
#ifdef HT_SHEET
    call ht_deck_start
#else
    call rq_check
#endif
#ifdef HT_RESERVE
.global ht_reserve
.type ht_reserve,@function
ht_reserve:
    .incbin "build/reserve.bin"
.size ht_reserve,.-ht_reserve
#endif
.global ht_scale_relay
.type ht_scale_relay,@function
ht_scale_relay:
    .incbin "build/scale_relay.bin"
.size ht_scale_relay,.-ht_scale_relay
.balign 64
.global ht_class_data
.type ht_class_data,@object
ht_class_data:
#ifdef HT_PROFILE_IMAGE
    .incbin HT_PROFILE_IMAGE
#elif defined(HT_LARGE_STACK)
    .incbin "build/intro-large.image"
#elif defined(HT_INTRO)
    .incbin "build/intro.image"
#else
    .incbin "build/verified-holtrace.image"
#endif
.size ht_class_data,.-ht_class_data
.section .note.GNU-stack,"",@progbits
