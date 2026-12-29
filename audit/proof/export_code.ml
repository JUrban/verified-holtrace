(* In this proof session ht_drive_mc is the driver linked to the export
   gate. HT_DRIVE_SET_SOUND consequently requires ht_export_contract. *)
needs "../../proof/export_boot.ml";;

let ht_ev_entry = new_definition
 `ht_ev_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids s <=>
    ht_suite_entry ht_ten_tail a bs pc stack ra b x y layout classes cells ends room limit pool base cap s /\
    bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\
    bytes_loaded s (word(pc+14613)) ht_slash_mc /\
    ht_ev_blank (FST layout) lb lc lh ids s`;;

let HT_EV_ENTRY_BYTES = prove
 (`!a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids s.
     ht_ev_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids s
     ==> bytes_loaded s (word pc) (ht_exports_program ht_ten_tail)`,
  SIMP_TAC[ht_ev_entry;ht_suite_entry;HT_EXPORTS_BYTES]);;

let ht_check_exports = ht_check_section (REWRITE_RULE[ht_nine_program] ht_exports_program)
  (ht_exportgate_mc::ht_slash_mc::ht_ten_defs) `ht_ten_tail`;;

let ht_exports_code_spec =
 `!bs a pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids.
    ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ==>
    hoare x86
      (ht_ev_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_EXPORTS_CODE = prove
 (ht_exports_code_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (LABEL_TAC "layout") THEN
  USE_THEN "layout" (fun lay ->
    let contract = REWRITE_RULE[ht_beta_sequent] (SPEC_ALL (MATCH_MP HT_EV_CONTRACT lay)) in
    let storage = REWRITE_RULE[ht_ev_layout;ht_ev_place;ht_suite_layout;ht_queue_boot;
      ht_boot;LET_DEF;LET_END_DEF] lay in
    MP_TAC (MATCH_MP HT_DRIVE_SET_SOUND (CONJ (hd(CONJUNCTS storage)) contract))) THEN
  REWRITE_TAC[hoare;ht_beta_sequent;FST;SND] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC HT_EV_INIT THEN ASM_REWRITE_TAC[GSYM ht_ev_entry]);;
