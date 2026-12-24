(* Reject C while an ordinary inference awaits its claim or after
   all descriptors have been consumed. The guards only read memory. *)
needs "../outer-proof/opaque_origin.ml";;

let ht_outer_guard_frame = new_definition
 `ht_outer_guard_frame = MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OUTER_GUARD_FRAME = prove
 (`!s t. ht_outer_guard_frame s t ==> read memory t = read memory s /\ ht_claim_regs s t /\
      read RSP t = read RSP s /\ read RDI t = read RDI s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_claim_regs;ht_outer_guard_frame] THEN HT_READ_FRAME_TAC);;

let ht_outer_guard_spec =
 `!pc ctx z n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+394) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = z /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = n)
     (\s. read RIP s = word(pc+737) \/
          read RIP s = word(pc+422) /\ z = word 0 /\ ~(n = word 0))
     ht_outer_guard_frame`;;

let HT_OUTER_GUARD = prove
 (ht_outer_guard_spec,
  REWRITE_TAC[ht_outer_guard_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC [1;2] THEN
  let branch q = ASM_CASES_TAC q THEN FIRST_X_ASSUM (fun h ->
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;h]) THEN ASSUME_TAC h) in
  let finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  branch `z = word 0:int64` THENL
   [X86_STEPS_TAC HT_OG_EXEC [3;4] THEN branch `n = word 0:int64` THEN finish;finish]);;

let HT_OUTER_GUARD_KEEP = prove
 (`!pc entry stack ra ctx symbols nc env tms names types nodes pin leftn
      nb tb mb ptr ws a bs b ys tbl s r.
    ht_outer_guard_frame s r /\
    ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn s /\
    ht_oc_ready T pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
    ht_ox_source T pc stack ctx pin a bs b ys tbl (LENGTH tms) s ==>
    ht_ou_live pc stack ra ctx symbols nc env tms names types nodes pin leftn r /\
    ht_oc_ready T pc entry stack ctx pin nb tb mb ptr ws names types nodes tms r /\
    ht_ox_source T pc stack ctx pin a bs b ys tbl (LENGTH tms) r`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OUTER_GUARD_FRAME) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_ou_live;ht_oc_ready;ht_ox_source;ht_protected;ht_digits;ht_shorts;READ_COMPONENT_COMPOSE]);;

let HT_OUTER_GUARD_JOIN = prove
 (`!stack ctx symbols nc s r t.
    ht_outer_guard_frame s r /\ ht_ou_frame stack ctx symbols nc r t ==>
    ht_ou_frame stack ctx symbols nc s t`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OUTER_GUARD_FRAME) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_ou_frame;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE]);;
