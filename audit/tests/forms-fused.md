# Instruction forms in the linked checker, fused application

The 14 compact interners each save three bytes by returning zero on a
full-table miss via `31 c0 c3` (XOR and RET) inside the little-endian
IMUL immediate `0x61c3c031`. The counts include both decodings.
See [the coverage notes](../SOUNDNESS.md#which-x86-instructions-are-used).

| Form | Core | Starter | Representative bytes or harness |
|---|---:|---:|---|
| `add m64,i8` | 3 | 0 | 488344242030 |
| `add r32,i32` | 3 | 0 | 81c100020000 |
| `add r32,r32` | 3 | 0 | 4401c8 |
| `add r64,i32` | 4 | 0 | 4881c7d8000000 |
| `add r64,i8` | 76 | 0 | 4983c030 |
| `add r64,m64` | 2 | 0 | 4c034c2420 |
| `add r64,r64` | 87 | 0 | 4801d6 |
| `and r32,i32` | 143 | 0 | 4181e1ff030000 |
| `and r32,r32` | 17 | 0 | 21d0 |
| `and r64,i32` | 4 | 0 | 4881e1ffffff7f |
| `bsf r64,r64` | 2 | 0 | 480fbcc0 |
| `bt r32,i8` | 1 | 0 | 0fbae20f |
| `bt r32,r32` | 1 | 0 | 0fa3d0 |
| `bt r64,i8` | 3 | 0 | 480fbae000, 480fbae31f, 490fbae13e |
| `bts r32,i8` | 2 | 0 | 0fbaea0f |
| `bts r32,r32` | 19 | 0 | 410fabc9, 0fabca, 410fabc0 |
| `bts r64,i8` | 6 | 0 | 480fbaee3f, 480fbae93f, 480fbaee20, 480fbaeb20, 490fbaeb3e |
| `call rel32` | 169 | 0 | call |
| `cmovb r32,r32` | 3 | 0 | 410f42c1 |
| `cmovb r64,r64` | 17 | 0 | 480f42c6 |
| `cmove r64,m64` | 2 | 0 | 480f444c2420 |
| `cmovne r64,r64` | 2 | 0 | 480f45f0 |
| `cmp m16,i16` | 1 | 0 | 66817c24202031 |
| `cmp m64,i8` | 58 | 0 | 48837c242001 |
| `cmp m64,r64` | 20 | 0 | 48396c2420 |
| `cmp m8,i8` | 72 | 0 | 807c24200a |
| `cmp m8,r8` | 1 | 0 | 384c2420 |
| `cmp r32,i8` | 17 | 0 | 83fa65 |
| `cmp r32,m32` | 20 | 0 | 3b442420 |
| `cmp r32,r32` | 26 | 0 | 4439c8 |
| `cmp r64,i32` | 19 | 0 | 483d6e756601 |
| `cmp r64,i8` | 224 | 0 | 4883fd01 |
| `cmp r64,m64` | 41 | 0 | 4c3b4c2420 |
| `cmp r64,r64` | 238 | 0 | 4839f0 |
| `cmp r8,i8` | 6 | 0 | 3c5e |
| `cmp r8,m8` | 9 | 0 | 443a7c2420 |
| `cmp r8,r8` | 2 | 0 | 4438d8 |
| `dec m64` | 3 | 0 | 48ff4c2420 |
| `dec r64` | 292 | 0 | 49ffc9 |
| `imul r32,r32,i8` | 1 | 0 | 6bc807 |
| `imul r64,r64,i32` | 17 | 0 | 4c69c931c0c361 |
| `inc r64` | 138 | 0 | 48ffc1 |
| `ja rel32` | 2 | 0 | branch |
| `ja rel8` | 7 | 0 | branch |
| `jae rel32` | 44 | 0 | branch |
| `jae rel8` | 73 | 0 | branch |
| `jb rel32` | 23 | 0 | branch |
| `jb rel8` | 48 | 0 | branch |
| `jbe rel32` | 1 | 0 | branch |
| `jbe rel8` | 5 | 0 | branch |
| `je rel32` | 101 | 0 | branch |
| `je rel8` | 470 | 0 | branch |
| `jmp rel32` | 50 | 0 | branch |
| `jmp rel8` | 146 | 0 | branch |
| `jne rel32` | 59 | 0 | branch |
| `jne rel8` | 299 | 0 | branch |
| `js rel8` | 3 | 0 | branch |
| `lea r32,addr` | 41 | 0 | 448d4400fe |
| `lea r64,addr` | 203 | 1 | 488d8000020000 |
| `lea r64,rip` | 2 | 1 | call |
| `mov m32,r32` | 37 | 0 | 44894c2420 |
| `mov m64,i32` | 7 | 4 | 48c744242003000000 |
| `mov m64,r64` | 148 | 9 | 4889442420 |
| `mov r32,i32` | 117 | 1 | b802000000 |
| `mov r32,m32` | 160 | 0 | 448b4c2420 |
| `mov r32,r32` | 67 | 0 | 89ce |
| `mov r64,i32` | 55 | 1 | 48c7c001000000 |
| `mov r64,m64` | 852 | 3 | 488b4c2420 |
| `mov r64,r64` | 500 | 0 | 4d89c2 |
| `mov r8,m8` | 3 | 0 | 8a442420 |
| `movabs r64,i64` | 21 | 1 | 48b80400000003000000 |
| `movq r64,xmm` | 5 | 0 | 66490f7ec6 |
| `movq xmm,r64` | 5 | 0 | 66490f6ec7 |
| `movzx r32,m16` | 1 | 0 | 440fb7542420 |
| `movzx r32,m8` | 29 | 0 | 0fb6442420 |
| `movzx r32,r8` | 1 | 0 | 0fb6c9 |
| `movzx r64,m8` | 140 | 0 | 480fb64c2420 |
| `nop` | 118 | 0 | 90 |
| `not r64` | 14 | 0 | 48f7d0 |
| `or r32,m32` | 2 | 0 | 0b542420 |
| `or r32,r32` | 2 | 0 | 09f0 |
| `or r64,r64` | 7 | 0 | 4d09d9 |
| `pop r64` | 147 | 0 | stack |
| `push r64` | 197 | 0 | stack |
| `ret` | 359 | 0 | call |
| `shl r64,i8` | 217 | 0 | 48c1e61f |
| `shr r32,1` | 20 | 0 | d1e8 |
| `shr r32,i8` | 2 | 0 | c1e803 |
| `shr r64,1` | 2 | 0 | 48d1e9 |
| `shr r64,i8` | 260 | 0 | 48c1e820 |
| `sub m64,i8` | 1 | 0 | 48836c242002 |
| `sub r32,i32` | 2 | 0 | 2d20202020 |
| `sub r32,i8` | 2 | 0 | 83e801 |
| `sub r64,i32` | 4 | 0 | 4881efd8000000 |
| `sub r64,i8` | 24 | 0 | 4883e80b |
| `sub r64,r64` | 56 | 0 | 4829fe |
| `sub r8,i8` | 3 | 0 | 2c20 |
| `test m32,r32` | 1 | 0 | 4485442420 |
| `test r32,r32` | 25 | 0 | 85c0 |
| `test r64,r64` | 296 | 0 | 4d85c9 |
| `xor r32,r32` | 199 | 0 | 31c0 |
