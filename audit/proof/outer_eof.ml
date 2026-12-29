(* The typed driver uses every nonzero value of the pending-definition
   word for rejection, including pending subset introductions. *)
needs "../outer-proof/opaque_post.ml";;

let HT_OG_END = prove
 (`!pc ctx sp ra fresh count.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\ read RDX s = word 0 /\
          read RSP s = sp /\ read (memory :> bytes64 sp) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = fresh /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = count)
     (\s. (read RIP s = ra /\ read RSP s = word_add sp (word 8) /\ read RAX s = word 0) \/
          (read RIP s = word_sub (word pc) (word 14956) /\ read RSP s = sp /\
           fresh = word 0 /\ count = word 0))
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC (1--5) THEN
  ht_og_branch_tac HT_OG_EXEC `fresh:int64 = word 0` 6 THENL
   [X86_STEPS_TAC HT_OG_EXEC [7] THEN ht_og_branch_tac HT_OG_EXEC `count:int64 = word 0` 8 THENL
     [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN
      CONV_TAC WORD_REDUCE_CONV;
      X86_STEPS_TAC HT_OG_EXEC [9]];
    X86_STEPS_TAC HT_OG_EXEC [7]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OG_FINISH_FRAME = prove
 (`!stack s t. ht_sm_return_frame s t ==>
    ht_drive_frame stack s t /\
    read RBX t = read RBX s /\ read RCX t = read RCX s /\
    read RDX t = read RDX s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read memory t = read memory s`,
  GEN_TAC THEN REWRITE_TAC[ht_sm_return_frame;ht_drive_frame] THEN
  REWRITE_TAC[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;FORALL_AND_THM] THEN
  REPEAT CONJ_TAC THEN TRY HT_READ_FRAME_TAC THEN
  REWRITE_TAC[GSYM subsumed;ETA_AX;SOME_FLAGS] THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_OG_FINISH_OFFSET = prove
 (`!pc. word_sub (word(pc+15185)) (word 14956):int64 = word(pc+229)`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;
