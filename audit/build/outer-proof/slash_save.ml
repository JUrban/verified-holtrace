(* Reject empty names, allocation failures and previously used labels.
   Only successful names change the exported slot and dictionary size. *)
needs "../outer-proof/marks.ml";;

let ht_slash_save_frame = new_definition
 `ht_slash_save_frame ctx ids j =
      (MAYCHANGE [RIP;RSP;RAX;RDI;RCX] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 320));
                  memory :> bytes64 (word_add ids (word (8*j)))])`;;

let ht_slash_save_spec =
 `!pc stack ctx ids cap ra i j count prior.
    cap < 2 EXP 31 /\ j <= cap /\ j < 2 EXP 64 /\ i + 1 < 2 EXP 64 /\
    nonoverlapping (ctx,352) (ids,8*(cap+1)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_slash_mc);(stack,8)]
      [(ctx,352);(ids,8*(cap+1))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_slash_mc /\ read RIP s = word(pc+72) /\
           read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
           read RBX s = ctx /\ read RAX s = word j /\ read RCX s = word i /\
           read RDX s = word count /\ ht_mark ids j s = prior /\
           read (memory :> bytes64 (word_add ctx (word 344))) s = ids)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\ ~(j=0) /\ prior = word 0 /\
            read (memory :> bytes64 (word_add ctx (word 320))) s = word count /\
            ht_mark ids j s = word(i+1)))
      (ht_slash_save_frame ctx ids j)`;;

let HT_SLASH_SAVE = prove
 (ht_slash_save_spec,
  REWRITE_TAC[ALL;ALLPAIRS;ht_mark;fst HT_SLASH_EXEC;ht_slash_save_frame;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SLASH_EXEC [1] THEN
  SUBGOAL_THEN `val(word j:int64) = j` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  ASM_CASES_TAC `j = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th;VAL_WORD_0]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SLASH_EXEC [2] THENL
   [X86_STEPS_TAC HT_SLASH_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_SLASH_EXEC [3] THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add ids (word (8 * val(word j:int64))))) s3 = prior`
   ASSUME_TAC THENL [ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64];ALL_TAC] THEN
  X86_STEPS_TAC HT_SLASH_EXEC [4] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;WORD_SUB_0]) THEN
  ASM_CASES_TAC `prior:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SLASH_EXEC [5] THENL
   [ALL_TAC;X86_STEPS_TAC HT_SLASH_EXEC [6;7] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  X86_STEPS_TAC HT_SLASH_EXEC [6;7] THEN
  SUBGOAL_THEN `val(word j:int64) = j` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT];ALL_TAC] THEN
  X86_STEPS_TAC HT_SLASH_EXEC (8--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN MONOTONE_MAYCHANGE_TAC);;
