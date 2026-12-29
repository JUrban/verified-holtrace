(* The bad exit returns 0. Fallthrough at pc+114 preserves the
   arguments needed by the complete checker. *)
needs "../../proof/manifest_loop.ml";;

let HT_MF_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+102) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MF_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_mf_preserved = new_definition
 `ht_mf_preserved s t <=>
    read memory t = read memory s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ ht_claim_regs s t`;;

let HT_MF_REJECT_KEEP = prove
 (`!s t. ht_sm_return_frame s t ==> ht_mf_preserved s t`,
  REWRITE_TAC[ht_sm_return_frame;ht_mf_preserved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_manifest_spec =
 `!pc stack ra ctx p pins. LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RDX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\ ht_pins p pins s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+114) /\ read RSP s = stack /\ ht_mf_unique (MAP SND (MAP FST pins)))
     ht_mf_preserved`;;

let HT_MANIFEST = prove
 (ht_manifest_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_mf_preserved] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`p:int64`;
    `pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`] HT_MF_ENTRY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_mf_preserve) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ALL_TAC;ht_mf_pass] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_MF_REJECT) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mf_preserved;ht_claim_regs] o MATCH_MP HT_MF_REJECT_KEEP)) THEN
    ht_mf_pass]);;
