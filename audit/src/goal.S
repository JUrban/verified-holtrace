/* Exact goal on the named DAG. RDI is the context and RAX is a typed
   reference to the sole term of the last sequent. Follow children only
   after checking the parent constructor. All IDs are one-based. */
#include "layout.h"
.text
.global ht_goal_code
.type ht_goal_code,@function
ht_goal_code:
    mov HT_TERMS(%rdi),%rdx
    mov HT_TYPES(%rdi),%rcx
    mov HT_NAMES(%rdi),%rsi
    shr $32,%rax
    /* Outer application. Keep the right term in r9. */
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%r9d
    and $0x7fffffff,%r9d
    shr $31,%rax
    and $0x7fffffff,%eax
    /* Inner application. Keep the left term in r8. */
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%r8d
    and $0x7fffffff,%r8d
    shr $31,%rax
    and $0x7fffffff,%eax
    /* Equality primitive at Bool. Keep its type in r11. */
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %eax,%r11d
    and $0x7fffffff,%r11d
    shr $31,%rax
    mov $0x80000000,%r10d
    cmp %r10,%rax
    jne .Lno
    mov %r11,%rax
    dec %rax
    shl $4,%rax
    cmpq $0,(%rcx,%rax)
    jne .Lno
    /* The named variable p. The name key for a singleton has tail 0. */
    mov %r9,%rax
    dec %rax
    shl $4,%rax
    mov (%rdx,%rax),%rax
    mov %rax,%r10
    shr $62,%r10
    jne .Lno
    mov %eax,%r10d
    and $0x7fffffff,%r10d
    cmp %r11,%r10
    jne .Lno
    shr $31,%rax
    dec %rax
    shl $4,%rax
    cmpq $112,(%rsi,%rax)
    jne .Lno
    /* The redex must be an application to this same variable. */
    dec %r8
    shl $4,%r8
    mov (%rdx,%r8),%rax
    mov %rax,%r10
    shr $62,%r10
    cmp $2,%r10
    jne .Lno
    mov %eax,%r10d
    and $0x7fffffff,%r10d
    cmp %r9,%r10
    jne .Lno
    shr $31,%rax
    and $0x7fffffff,%eax
    /* Its function is the exact abstraction with binder and body p. */
    dec %rax
    shl $4,%rax
    mov $3,%r10d
    shl $31,%r10
    add %r9,%r10
    shl $31,%r10
    add %r9,%r10
    cmp %r10,(%rdx,%rax)
    jne .Lno
    mov $1,%eax
    ret
.Lno:
    xor %eax,%eax
    ret
.size ht_goal_code, .-ht_goal_code
.section .note.GNU-stack,"",@progbits
