(* The pending left children fit in one word. While comparing the
   right children, all earlier pending pairs must remain intact. *)
needs "../outer-proof/slookup.ml";;

let ht_sm_push_frame = new_definition
 `ht_sm_push_frame w d =
    MAYCHANGE [RIP;RAX;R9;R10;R11;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (ht_cell w d)]`;;

let ht_sm_push_spec =
 `!pc w d x y. d < 393216 /\ nonoverlapping (word pc,254) (ht_cell w d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+144) /\
          read R14 s = word d /\ read R15 s = w /\ read R9 s = x /\ read R10 s = y /\
          read R11 s = x /\ read RAX s = y)
     (\s. read RIP s = word(pc+16) /\ read R14 s = word(SUC d) /\
          read R9 s = ht_lo31 x /\ read R10 s = ht_lo31 y /\
          read (memory :> bytes64 (ht_cell w d)) s =
             ht_pack 0 (val(ht_hi31 x)) (val(ht_hi31 y)))
     (ht_sm_push_frame w d)`;;

let ht_sm_pop_frame = new_definition
 `ht_sm_pop_frame = MAYCHANGE [RIP;R9;R10;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_sm_pop_spec =
 `!pc w d x y. d < 393216 /\ val(x:int64) < 2 EXP 31 /\ val(y:int64) < 2 EXP 31 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\ read RIP s = word(pc+214) /\
          read R14 s = word(SUC d) /\ read R15 s = w /\
          read (memory :> bytes64 (ht_cell w d)) s = ht_pack 0 (val x) (val y))
     (\s. read RIP s = word(pc+16) /\ read R14 s = word d /\
          read R9 s = x /\ read R10 s = y)
     ht_sm_pop_frame`;;

let HT_SM_PUSH = prove
 (ht_sm_push_spec,
  REWRITE_TAC[ht_sm_push_frame;SOME_FLAGS;ht_cell;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SMATCH_EXEC (1--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;ht_pack;WORD_MUL;WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

let HT_SM_POP = prove
 (ht_sm_pop_spec,
  REWRITE_TAC[ht_sm_pop_frame;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ ~(word(SUC d):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `d < 393216 ==> d < 2 EXP 64 /\ SUC d < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SMATCH_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_SMATCH_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(d+1)) (word 1):int64 = word d`]) THEN
  X86_STEPS_TAC HT_SMATCH_EXEC (4--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM ht_lo31] THEN
  ASM_SIMP_TAC[HT_UNPACK;ARITH_RULE `0 < 4`;WORD_VAL;MULT_CLAUSES;ADD_CLAUSES]);;
