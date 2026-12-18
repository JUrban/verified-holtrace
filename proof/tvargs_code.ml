(* The row count also bounds writes to the caller's vector.
   R15 counts completed entries, R14 points to the next row. *)
needs "../../proof/tvfind.ml";;

let ht_tvargs_mc = define_assert_from_elf "ht_tvargs_mc" "../tvargs.o"
 ([0x4d;0x89;0xee;0x45;0x31;0xff;0x4d;0x39;0xe7;0x74;0x2a;0x48;
   0x8b;0x3b;0x48;0x8b;0x73;0x20;0x48;0x8b;0x53;0x28;0x49;0x8b;
   0x0e;0x4d;0x8b;0x46;0x08;0xe8;0x1e;0x00;0x00;0x00;0x48;0x85;
   0xc0;0x74;0x18;0x4a;0x89;0x44;0xfd;0x00;0x49;0xff;0xc7;0x49;
   0x83;0xc6;0x10;0xeb;0xd1;0x4d;0x89;0xe3;0x31;0xc9;0xb8;0x01;
   0x00;0x00;0x00;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tvfind_mc))));;

let HT_TVARGS_EXEC = X86_MK_EXEC_RULE ht_tvargs_mc;;
let HT_VA_FIND_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tvargs_mc ht_tvfind_mc 64;;

let ht_va_open = new_definition
 `ht_va_open = MAYCHANGE [RIP;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_va_push = new_definition
 `ht_va_push stack = MAYCHANGE [RIP;RSP;RDI;RSI;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_va_put = new_definition
 `ht_va_put arr j = MAYCHANGE [RIP;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes64 (word_add arr (word(8*j)))]`;;

let ht_va_exit = new_definition
 `ht_va_exit = MAYCHANGE [RIP;RSP;RAX;R11;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_VA_OPEN = prove
 (`!pc row. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvargs_mc /\ read RIP s = word pc /\ read R13 s = row)
     (\s. read RIP s = word(pc+6) /\ read R14 s = row /\ read R15 s = word 0) ht_va_open`,
  REWRITE_TAC[ht_va_open;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TVARGS_EXEC [1;2]);;

let ht_va_push_spec =
 `!pc stack ctx nb tb nt row a len j n.
    j < n /\ n < 2 EXP 64 /\ nonoverlapping (row,16) (word_sub stack (word 8),8) /\
    nonoverlapping (word pc,156) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tvargs_mc /\ read RIP s = word(pc+6) /\
          read RSP s = stack /\ read RBX s = ctx /\ read R12 s = word n /\
          read R14 s = row /\ read R15 s = word j /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 40))) s = word nt /\
          read (memory :> bytes64 row) s = a /\
          read (memory :> bytes64 (word_add row (word 8))) s = word len)
     (\s. read RIP s = word(pc+64) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+34) /\
          read RDI s = nb /\ read RSI s = tb /\ read RDX s = word nt /\
          read RCX s = a /\ read R8 s = word len /\
          read (memory :> bytes64 row) s = a /\
          read (memory :> bytes64 (word_add row (word 8))) s = word len) (ht_va_push stack)`;;

let HT_VA_PUSH = prove
 (ht_va_push_spec,
  REWRITE_TAC[ht_va_push;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word j:int64 = word n)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `j < n /\ n < 2 EXP 64 ==> j < 2 EXP 64`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TVARGS_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;ASSUME `~(word j:int64 = word n)`]) THEN
  X86_STEPS_TAC HT_TVARGS_EXEC (2--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VA_DONE = prove
 (`!pc stack ra n. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvargs_mc /\ read RIP s = word(pc+6) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read R15 s = word n /\ read R12 s = word n)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = word 1 /\ read RCX s = word 0 /\ read R11 s = word n)
     ht_va_exit`,
  REWRITE_TAC[ht_va_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TVARGS_EXEC [1] THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  X86_STEPS_TAC HT_TVARGS_EXEC (2--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VA_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_tvargs_mc /\ read RIP s = word(pc+34) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_va_exit`,
  REWRITE_TAC[ht_va_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_TVARGS_EXEC [1;2;3]);;

let ht_va_put_spec =
 `!pc row arr j i. j < 2 EXP 64 /\ ~(i = word 0) /\
    nonoverlapping (word pc,156) (word_add arr (word(8*j)),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tvargs_mc /\ read RIP s = word(pc+34) /\
          read RBP s = arr /\ read R14 s = row /\ read R15 s = word j /\ read RAX s = i)
     (\s. read RIP s = word(pc+6) /\ read R14 s = word_add row (word 16) /\
          read R15 s = word(SUC j) /\ read (memory :> bytes64 (word_add arr (word(8*j)))) s = i)
     (ht_va_put arr j)`;;

let HT_VA_PUT = prove
 (ht_va_put_spec,
  REWRITE_TAC[ht_va_put;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word j:int64) = j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TVARGS_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD;ADD1]);;
