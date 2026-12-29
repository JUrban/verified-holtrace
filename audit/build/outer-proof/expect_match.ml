(* The three comparison sites test all sixteen bits of the supplied
   token. Each mismatch returns via the same rejection path. *)
needs "../outer-proof/expect_peek.ml";;

let ht_ex_compare_spec =
 `!pc off tok w. (off = 186 \/ off = 226 \/ off = 267) /\ tok < 65536 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+off) /\
           read R10 s = word_zx (w:int16) /\ read RCX s = word tok)
      (\s. read RIP s = word(pc + (if val w = tok then off+5 else 306)))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_EX_COMPARE = prove
 (ht_ex_compare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_EXPECT_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0;GSYM VAL_EQ;VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASSUME_TAC (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[DIMINDEX_16] (ISPEC `w:int16` VAL_BOUND))) THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 65536 ==> n < 4294967296 /\ n < 18446744073709551616`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_EX_AGAIN = prove
 (`!pc. ensures x86
      (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+231))
      (\s. read RIP s = word(pc+34))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_EXPECT_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_EX_ROOM = prove
 (`!pc n. n <= 393216 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+191) /\ read R14 s = word n)
      (\s. read RIP s = word(pc + (if n < 393216 then 200 else 306)))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_EX_LEAVE = prove
 (`!pc n. n <= 393216 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+272) /\ read R14 s = word n)
      (\s. read RIP s = word(pc + (if n = 0 then 295 else 277)))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_EX_FINISH = prove
 (`!pc n. n < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+295) /\ read R11 s = word n)
      (\s. read RIP s = word(pc + (if n = 0 then 300 else 306)))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_EX_RETURN = prove
 (`!pc stack ra ok.
    ensures x86
      (\s. bytes_loaded s (word pc) ht_expect_mc /\
           read RIP s = word(pc + (if ok then 300 else 306)) /\
           read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = word(if ok then 1 else 0))
      (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[FORALL_BOOL_THM;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_EXPECT_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
