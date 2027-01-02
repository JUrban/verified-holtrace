(* The 16-byte stride has three meaningful words. There is no proof
   obligation on the padding word, which the append leaves untouched. *)
needs "../../proof/bin_publish_code.ml";;

let ht_bt_rows = new_definition
 `ht_bt_rows kt s i l r h <=>
    read (memory :> bytes32 (ht_bin_slot kt i 0)) s = l /\
    read (memory :> bytes32 (ht_bin_slot kt i 4)) s = r /\
    read (memory :> bytes32 (ht_bin_slot kt i 8)) s = h`;;

let HT_PUB_WRITE = prove
 (`!pc stack ra kt z (l:int32) (r:int32) (h:int32).
    nonoverlapping (word pc,LENGTH ht_bin_publish_mc) (ht_bin_slot kt z 0,16) /\
    nonoverlapping (stack,8) (ht_bin_slot kt z 0,16)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_publish_mc /\ read RIP s = word(pc+66) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = kt /\ read RSI s = word_zx z /\ read RCX s = word_zx l /\
          read R8 s = word_zx r /\ read R9 s = word_zx h)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          read RAX t = word 1 /\ ht_bt_rows kt t z l r h)
     (MAYCHANGE [RIP;RSP;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(ht_bin_slot kt z 0,16)])`,
  REWRITE_TAC[ht_bt_rows] THEN ht_pub_start THEN ht_pub_steps (1--6) THEN ht_pub_finish);;

let HT_PUB_WRITE_KEEP = ht_bin_preserve_rule HT_PUB_WRITE `[(ht_bin_slot kt z 0,16)]`;;

let HT_PUB_FAIL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_publish_mc /\ read RIP s = word(pc+55) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ read RAX t = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_pub_start THEN ht_pub_steps [1;2] THEN ht_pub_finish);;

let HT_PUB_FAIL_KEEP = ht_bin_preserve_rule HT_PUB_FAIL `[]:(int64#num)list`;;

let HT_PUB_RAW = prove
 (`!pc stack ra kt z ar l r h.
    nonoverlapping (word pc,LENGTH ht_bin_publish_mc) (ht_bin_slot kt z 0,16) /\
    nonoverlapping (stack,8) (ht_bin_slot kt z 0,16)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_publish_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [kt;word_zx z;word_zx ar;word_zx l;word_zx r;word_zx h] s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (if ht_pub_ready z ar l r h then read RAX t = word 1 /\ ht_bt_rows kt t z l r h
           else read RAX t = word 0))
     (ht_bin_preserve [(ht_bin_slot kt z 0,16)])`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_BIN_CHAIN_TAC(SPEC_ALL HT_PUB_TEST) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_PUB_KEEP)) THEN
  SUBGOAL_THEN `bytes_loaded u (word pc) ht_bin_publish_mc /\
    read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BIN_OUTSIDE) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HT_BIN_CODE THEN
    MAP_EVERY EXISTS_TAC [ht_bi_nil;`s:x86state`] THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  ASM_CASES_TAC `ht_pub_ready z ar l r h` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [MP_TAC(SPEC_ALL HT_PUB_WRITE) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (ASSUME_TAC o MATCH_MP HT_PUB_WRITE_KEEP));
    HT_BIN_CHAIN_TAC(SPEC_ALL HT_PUB_FAIL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (ASSUME_TAC o MATCH_MP HT_PUB_FAIL_KEEP))] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BIN_PRESERVE_ZERO THEN ASM_REWRITE_TAC[]);;
