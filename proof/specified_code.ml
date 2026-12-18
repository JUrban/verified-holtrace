(* The specialized driver includes the export gate and the expected
   term comparator. The caller chooses the target, independently of bs. *)
needs "../../proof/export_code.ml";;
needs "../../proof/specified_contract.ml";;

let ht_sg_entry = new_definition
 `ht_sg_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws s <=>
    ht_ev_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids s /\
    ht_sg_goal (FST layout) ptr ws s`;;

let HT_SG_ENTRY_BYTES = prove
 (`!a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws s.
     ht_sg_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws s
     ==> bytes_loaded s (word pc) (ht_exports_program ht_ten_tail)`,
  REWRITE_TAC[ht_sg_entry] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_EV_ENTRY_BYTES));;

let HT_SG_EQUIPPED = prove
 (`!pc. ht_sg_equipped pc`,
  REWRITE_TAC[ht_sg_equipped] THEN REPEAT GEN_TAC THEN
  MP_TAC (SPECL [`s:x86state`;`pc+6622`] HT_TARGET_BYTES) THEN
  REWRITE_TAC[GSYM ADD_ASSOC;ARITH]);;

let ht_specified_code_spec =
 `!bs a pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws goal.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal ==>
    hoare x86
      (ht_sg_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ([],goal) /\
            ht_derives [] goal))`;;

let HT_SPECIFIED_CODE = prove
 (ht_specified_code_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let contract = SPEC_ALL (MATCH_MP (REWRITE_RULE[HT_SG_EQUIPPED] HT_SG_CONTRACT) h) in
    let storage = REWRITE_RULE[ht_sg_layout;ht_ev_layout;ht_ev_place;ht_suite_layout;ht_queue_boot;
      ht_boot;LET_DEF;LET_END_DEF] h in
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_sg_layout;LET_DEF;LET_END_DEF] h) THEN
    MP_TAC (MATCH_MP HT_DRIVE_SET_SOUND (CONJ (hd(CONJUNCTS storage)) contract))) THEN
  REWRITE_TAC[hoare] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN REWRITE_TAC[ht_sg_entry;ht_ev_entry] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HT_EV_START THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SG_SAFE THEN ASM_REWRITE_TAC[]);;
