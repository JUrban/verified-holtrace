(* The hook is appended at old gate + 10535. At EOF it may resume the
   ordinary goal check only when the declaration cursor has run out. *)
needs "../../proof/typed_route.ml";;
needs "../../proof/typed_pins.ml";;

let ht_an_watch = new_definition
 `ht_an_watch (tag:int64) (fresh:int64) (left:int64) <=>
    ~(left = word 0) /\ (tag = word 67 \/ tag = word 116 /\ 2 < val fresh)`;;

let ht_an_test n test =
  X86_STEPS_TAC HT_ANCHOR_EXEC [n] THEN ht_og_branch_tac HT_ANCHOR_EXEC test (n+1);;

let ht_an_displacement =
  REWRITE_TAC[WORD_ADD;WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`] THEN
  CONV_TAC WORD_REDUCE_CONV;;

let HT_AN_EOF = prove
 (`!pc ctx stack ra left.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 504))) s = left /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. if left = word 0 then read RIP s = word_sub (word pc) (word 10535) /\ read RSP s = stack
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_an_test 1 `left:int64 = word 0` THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC THEN ht_an_displacement;
    X86_STEPS_TAC HT_ANCHOR_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let ht_an_done =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_an_watch] THEN
  TRY MONOTONE_MAYCHANGE_TAC THEN ht_an_displacement;;

let HT_AN_ROUTE = prove
 (`!pc ctx tag fresh left.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\
          read RIP s = word(pc+17) /\ read RBX s = ctx /\ read RDX s = tag /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 504))) s = left)
     (\s. read RIP s = (if ht_an_watch tag fresh left then word(pc+54) else word_sub (word pc) (word 6957)))
     ht_tg_step`,
  REWRITE_TAC[ht_tg_step;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_an_test 1 `left:int64 = word 0` THENL
   [X86_STEPS_TAC HT_ANCHOR_EXEC [3] THEN ht_an_done;ALL_TAC] THEN
  ht_an_test 3 `tag:int64 = word 67` THENL [ht_an_done;ALL_TAC] THEN
  ht_an_test 5 `tag:int64 = word 116` THENL
   [ALL_TAC;X86_STEPS_TAC HT_ANCHOR_EXEC [7] THEN ht_an_done] THEN
  X86_STEPS_TAC HT_ANCHOR_EXEC [7;8] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;WORD_REDUCE_CONV `val(word 2:int64)`;GSYM LE_LT;NOT_LE]) THEN
  ASM_CASES_TAC `2 < val(fresh:int64)` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ht_an_done;X86_STEPS_TAC HT_ANCHOR_EXEC [9] THEN ht_an_done]);;

let ht_an_push = new_definition
 `ht_an_push stack =
    MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_AN_CALL = prove
 (`!pc stack. nonoverlapping (word pc,147) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anchor_mc /\
          read RIP s = word(pc+54) /\ read RSP s = stack)
     (\s. read RIP s = word_sub (word pc) (word 6957) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+59))
     (ht_an_push stack)`,
  REWRITE_TAC[ht_an_push] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ANCHOR_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY MONOTONE_MAYCHANGE_TAC THEN ht_an_displacement);;
