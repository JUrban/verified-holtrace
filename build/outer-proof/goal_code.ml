(* The named-goal comparison is read only. Full keys, including the
   singleton name and type, are checked. Intermediate addresses here
   are total word expressions. Each load follows its constructor test. *)
needs "../outer-proof/target.ml";;

let ht_key_addr = new_definition
 `ht_key_addr (base:int64) i =
     word_add base (word(1 * val (word_shl (word_sub (i:int64) (word 1)) 4)))`;;

let ht_lo31 = new_definition
 `ht_lo31 (k:int64):int64 =
     word_zx (word_and (word_zx k:int32) (word 2147483647))`;;

let ht_hi31 = new_definition
 `ht_hi31 k = ht_lo31 (word_ushr k 31)`;;

let ht_identity_key = new_definition
 `ht_identity_key (v:int64) =
     word_add (word_shl (word_add (word_shl (word 3) 31) v) 31) v`;;

let ht_goal_reads = new_definition
 `ht_goal_reads nb tb mb packed outer inner eqk tyk vk nk red fn s <=>
    read (memory :> bytes64 (ht_key_addr mb (word_ushr packed 32))) s = outer /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 outer))) s = inner /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 inner))) s = eqk /\
    read (memory :> bytes64 (ht_key_addr tb (ht_lo31 eqk))) s = tyk /\
    read (memory :> bytes64 (ht_key_addr mb (ht_lo31 outer))) s = vk /\
    read (memory :> bytes64 (ht_key_addr nb (word_ushr vk 31))) s = nk /\
    read (memory :> bytes64 (ht_key_addr mb (ht_lo31 inner))) s = red /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 red))) s = fn`;;

let ht_goal_test = new_definition
 `ht_goal_test outer inner eqk tyk vk nk red fn <=>
    word_ushr outer 62 = word 2 /\
    word_ushr (inner:int64) 62 = word 2 /\
    word_ushr eqk 31 = word 2147483648 /\
    tyk:int64 = word 0 /\
    word_ushr vk 62 = word 0 /\
    ht_lo31 vk = ht_lo31 eqk /\
    nk:int64 = word 112 /\
    word_ushr red 62 = word 2 /\
    ht_lo31 red = ht_lo31 outer /\
    fn = ht_identity_key (ht_lo31 outer)`;;

let ht_goal_code_spec =
 `!pc stack ra ctx nb tb mb packed outer inner eqk tyk vk nk red fn.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_goal_mc /\
          read RIP s = word pc /\ read RSP s = stack /\ read RDI s = ctx /\
          read RAX s = packed /\ read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          ht_goal_reads nb tb mb packed outer inner eqk tyk vk nk red fn s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ht_goal_test outer inner eqk tyk vk nk red fn
                       then word 1 else word 0)
     (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R8;R9;R10;R11] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_GOAL_ZX = WORD_BLAST
 `!x:int64. word_zx (word_zx (word_zx x:int32):int64):int32 = word_zx x`;;

let ht_goal_branch_tac i cond =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC (rand(concl(REWRITE_CONV[ht_lo31;ht_identity_key] cond))) THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_GOAL_EXEC [i] THENL
   [ALL_TAC; X86_STEPS_TAC HT_GOAL_EXEC [i+1;i+2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_goal_test;ht_lo31;ht_identity_key]];;

let HT_GOAL_CODE = prove
 (ht_goal_code_spec,
  REWRITE_TAC[SOME_FLAGS;ht_goal_reads;ht_key_addr;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_GOAL_EXEC (1--10) THEN
  ht_goal_branch_tac 11 `word_ushr (outer:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (12--21) THEN
  ht_goal_branch_tac 22 `word_ushr (inner:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (23--34) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_GOAL_ZX]) THEN
  ht_goal_branch_tac 35 `word_ushr (eqk:int64) 31 = word 2147483648` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (36--39) THEN
  ht_goal_branch_tac 40 `tyk:int64 = word 0` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (41--46) THEN
  ht_goal_branch_tac 47 `word_ushr (vk:int64) 62 = word 0` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (48--50) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_GOAL_ZX]) THEN
  ht_goal_branch_tac 51 `ht_lo31 vk = ht_lo31 eqk` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (52--55) THEN
  ht_goal_branch_tac 56 `nk:int64 = word 112` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (57--62) THEN
  ht_goal_branch_tac 63 `word_ushr (red:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (64--66) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_GOAL_ZX]) THEN
  ht_goal_branch_tac 67 `ht_lo31 red = ht_lo31 outer` THEN
  X86_STEPS_TAC HT_GOAL_EXEC (68--77) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[SYM (WORD_REDUCE_CONV `word_shl (word 3:int64) 31`)]) THEN
  ht_goal_branch_tac 78 `fn = ht_identity_key (ht_lo31 outer)` THEN
  X86_STEPS_TAC HT_GOAL_EXEC [79;80] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_goal_test;ht_lo31;ht_identity_key]);;
