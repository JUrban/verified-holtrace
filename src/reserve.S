/* After rq_check, before the existing scale relay. RAX carries the
   verdict. R13 points to a 60 GiB sparse mapping and RBP points to
   the external word and name descriptors. Replace all 64 context
   words. No incoming context field or table address is consulted. */
.intel_syntax noprefix
.text
.global ht_reserve
.type ht_reserve,@function
ht_reserve:
    /* Choose masks for the named and projected term stores. Both
       reserve space for all 2^28 heads. Bit 28 adds record capacity
       without affecting the 28-bit hash. */
    mov r10d,0x10000fff
    mov r11d,0x1003ffff
    cmp r12,65536
    cmova r10,r11
    mov r11d,0x10ffffff
    cmp r12,4194304
    cmova r10,r11
    mov r11d,0x17ffffff
    cmp r12,268435456
    cmova r10,r11
    mov r11d,0x1fffffff
    cmp r12,2147483647
    cmova r10,r11

.macro region offset,gib
    movabs r11,(\gib << 30)
    add r11,r13
    mov [r13+\offset],r11
.endm
.macro field offset,value
    mov qword ptr [r13+\offset],\value
.endm
.macro external offset,slot
    mov r11,[rbp+\slot]
    mov [r13+\offset],r11
.endm
    region 0,1                  /* names */
    field 8,0
    field 16,0xffffff
    region 24,2
    region 32,4                 /* types */
    field 40,0
    field 48,0xffffff
    region 56,5
    region 64,8                 /* named terms */
    field 72,0
    field 80,r10
    region 88,16
    region 96,18                /* wire types */
    field 104,0
    field 112,0x20000000
    region 120,22               /* wire terms */
    field 128,0
    field 136,0x20000000
    field 144,0
    field 152,0
    field 160,0
    field 168,0
    field 176,0
    region 184,26               /* theorem cells */
    field 192,0x20000000
    region 200,30               /* exclusive ends, including ends[0] */
    field 208,0x20000000
    region 216,35               /* projected terms */
    field 224,0
    field 232,r10
    region 240,43
    region 248,45               /* free variable masks */
    region 256,47               /* projection cache */
    field 264,0
    region 272,8
    shl r10,6
    field 280,r10
    region 288,49               /* operand IDs */
    field 296,0x20000000
    field 304,0
    region 312,53               /* labels */
    field 320,0
    field 328,0xffffff
    region 336,54
    region 344,56               /* exports */
    external 352,0              /* final goal */
    external 360,8
    region 368,57               /* symbols */
    external 376,16             /* name manifest */
    external 384,24
    field 392,0
    field 400,0
    external 408,32             /* axiom candidates */
    external 416,40
    external 424,48
    external 432,56
    external 440,64
    external 448,72
    region 456,59               /* operators grow down from ind */
    field 464,0
    field 472,0
    region 480,60               /* bijections grow down from here */
    field 488,0x100000
    external 496,80             /* declaration comparisons */
    external 504,88
.size ht_reserve,.-ht_reserve
.section .note.GNU-stack,"",@progbits
