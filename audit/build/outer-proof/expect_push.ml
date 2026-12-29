(* The work list contains pairs of 32-bit words. Its table selectors
   and dictionary IDs must both fit before pushing a suspended subtree. *)
needs "../outer-proof/expect_match.ml";;
needs "../outer-proof/ranges.ml";;

let ht_ex_word = new_definition
 `ht_ex_word (d:num,i:int64) = word_or (word_shl i 32) (word d)`;;

let HT_EX_ZX = prove
 (`!x:int64. val x < 2 EXP 32 ==> word_zx (word_zx x:int32) = x`,
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_32] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT;VAL_BOUND_64]);;

let HT_EX_UNPACK = prove
 (`!d i. d < 2 EXP 32 /\ val(i:int64) < 2 EXP 32 ==>
    (word_zx (word_zx (ht_ex_word (d,i)):int32):int64) = word d /\
    word_ushr (ht_ex_word (d,i)) 32 = i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_word] THEN STRIP_TAC THEN
  MP_TAC(SPEC `i:int64` HT_EX_ZX) THEN
  MP_TAC(SPEC `word d:int64` HT_EX_ZX) THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `n < 2 EXP 32 ==> n < 2 EXP 64`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST);;

let ht_ex_push_frame = new_definition
 `ht_ex_push_frame w n =
    MAYCHANGE [RIP;R9;R14] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes64 (ht_cell w n)]`;;

let HT_EX_PUSH = prove
 (`!pc w n d i. n < 393216 /\ nonoverlapping (word pc,316) (ht_cell w n,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+200) /\
          read R8 s = word d /\ read R9 s = i /\ read R14 s = word n /\ read R15 s = w)
     (\s. read RIP s = word(pc+34) /\ read R14 s = word(SUC n) /\
          read (memory :> bytes64 (ht_cell w n)) s = ht_ex_word (d,i))
     (ht_ex_push_frame w n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_push_frame;SOME_FLAGS;ht_cell;ht_ex_word] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let ht_ex_pop_frame = new_definition
 `ht_ex_pop_frame = MAYCHANGE [RIP;RAX;RDX;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_EX_POP = prove
 (`!pc w n d i. n < 393216 /\ d < 2 EXP 32 /\ val(i:int64) < 2 EXP 32 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_expect_mc /\ read RIP s = word(pc+277) /\
          read R14 s = word(SUC n) /\ read R15 s = w /\
          read (memory :> bytes64 (ht_cell w n)) s = ht_ex_word (d,i))
     (\s. read RIP s = word(pc+34) /\ read R14 s = word n /\ read RAX s = i /\ read RDX s = word d)
     ht_ex_pop_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_pop_frame;SOME_FLAGS;ht_cell] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_EXPECT_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(n+1)) (word 1):int64 = word n`]) THEN
  X86_STEPS_TAC HT_EXPECT_EXEC (2--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[HT_EX_UNPACK]);;
