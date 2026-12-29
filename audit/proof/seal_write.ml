(* The pair and scope paths push one or two new tasks. Both pop back
   to the original prefix. A collected type variable goes in the upper half. *)
needs "../../proof/seal_lookup.ml";;

let ht_seal_write = new_definition
 `ht_seal_write p n r =
    MAYCHANGE [RIP;RAX;R8;R9;R10;R11;r] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes(p,n)]`;;

let ht_seal_pair_spec =
 `!pc w d k x. d < 196608 /\ nonoverlapping (word pc,417) (ht_cell w d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+331) /\
          read R14 s = word d /\ read R15 s = w /\ read R9 s = k /\ read R10 s = x)
     (\s. ht_seal_next pc k (ht_lo31 x) s /\ read R14 s = word(SUC d) /\
          read (memory :> bytes64 (ht_cell w d)) s = ht_seal_word k (ht_hi31 x))
     (ht_seal_write (ht_cell w d) 8 R14)`;;

let HT_SEAL_PAIR = prove
 (ht_seal_pair_spec,
  REWRITE_TAC[ht_seal_write;ht_seal_next;SOME_FLAGS;ht_cell;ht_hi31;ht_lo31;ht_seal_word] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `d < 196608`]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC (2--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;WORD_ADD_SYM]);;

let ht_seal_scope_spec =
 `!pc w d x. d < 196607 /\ nonoverlapping (word pc,417) (ht_cell w d,16) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+266) /\
          read R14 s = word d /\ read R15 s = w /\ read R9 s = word 0 /\ read R10 s = x)
     (\s. ht_seal_next pc (word 0) (ht_hi31 x) s /\ read R14 s = word(SUC(SUC d)) /\
          read (memory :> bytes64 (ht_cell w d)) s = ht_seal_word (word 3) (ht_hi31 x) /\
          read (memory :> bytes64 (ht_cell w (SUC d))) s = ht_seal_word (word 0) (ht_lo31 x))
     (ht_seal_write (ht_cell w d) 16 R14)`;;

let HT_SEAL_SCOPE = prove
 (ht_seal_scope_spec,
  REWRITE_TAC[ht_seal_write;ht_seal_next;SOME_FLAGS;ht_cell;ht_hi31;ht_lo31;ht_seal_word] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ val(word(d+1):int64) = d+1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE
     `d < 196607 ==> d < 2 EXP 64 /\ d+1 < 2 EXP 64`];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `d < 196607`]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC (2--11) THEN RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC (12--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;WORD_SHL_0;WORD_ADD_0] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV));;

let ht_seal_add_spec =
 `!pc w d x. d < 196608 /\ nonoverlapping (word pc,417) (ht_cell (ht_seal_table T w) d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+118) /\
          read RCX s = word d /\ read R15 s = w /\ read RAX s = x)
     (\s. read RIP s = word(pc+384) /\ read RCX s = word(SUC d) /\
          read (memory :> bytes64 (ht_cell (ht_seal_table T w) d)) s = x)
     (ht_seal_write (ht_cell (ht_seal_table T w) d) 8 RCX)`;;

let HT_SEAL_ADD = prove
 (ht_seal_add_spec,
  REWRITE_TAC[ht_seal_write;SOME_FLAGS;ht_cell;ht_seal_table;WORD_RULE
    `word_add (word_add w (word 1572864)) (word (8 * n)):int64 =
     word_add w (word (8 * n + 1572864))`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `d < 196608`]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC (2--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD]);;
