(* The name cursor decodes one suffix octet and consumes one byte.
   A nonzero ID is required before indexing the name dictionary. *)
needs "../../proof/defhead_code.ml";;

let ht_dh_scan = new_definition
 `ht_dh_scan = MAYCHANGE [RIP;RAX;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_dh_saved = new_definition
 `ht_dh_saved s t <=>
    ht_dh_base s t /\ read RBP t = read RBP s /\ read R14 t = read R14 s`;;

let HT_DH_SCAN = prove
 (`!s t. ht_dh_scan s t ==> ht_dh_saved s t`,
  REWRITE_TAC[ht_dh_scan;ht_dh_saved;ht_dh_base;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_DH_END = prove
 (`!pc i. ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word(pc+55) /\
          read RCX s = word 0 /\ read RAX s = i)
     (\s. read RIP s = word(pc + (if i = word 0 then 100 else 92))) ht_dh_scan`,
  REWRITE_TAC[ht_dh_scan;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_DH_EXEC (1--3) THEN ht_dh_branch `i:int64 = word 0` 4 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_DH_SHORT = prove
 (`!pc n. SUC n < 2 EXP 64 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word(pc+55) /\
          read RCX s = word(SUC n) /\ read RAX s = word 0)
     (\s. read RIP s = word(pc+92)) ht_dh_scan`,
  REWRITE_TAC[ht_dh_scan;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DH_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_DH_EXEC [2;3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_dh_step_spec =
 `!pc nb i p n w c. SUC n < 2 EXP 64 /\ ~(i = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word(pc+55) /\
          read RCX s = word(SUC n) /\ read RAX s = i /\ read RDI s = nb /\ read RSI s = p /\
          read (memory :> bytes64 (ht_key_addr nb i)) s = w /\ read (memory :> bytes8 p) s = c)
     (\s. if word_zx w:byte = c then
            read RIP s = word(pc+55) /\ read RAX s = word_ushr w 8 /\
            read RSI s = word_add p (word 1) /\ read RCX s = word n
          else read RIP s = word(pc+92)) ht_dh_scan`;;

let HT_DH_STEP = prove
 (ht_dh_step_spec,
  REWRITE_TAC[ht_dh_scan;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DH_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_DH_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(i:int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_DH_EXEC (4--8) THEN RULE_ASSUM_TAC(REWRITE_RULE[HT_DH_BYTE]) THEN
  ht_dh_branch `word_zx (w:int64):byte = c` 9 THENL [X86_STEPS_TAC HT_DH_EXEC (10--13);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;
