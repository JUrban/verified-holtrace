(* In this proof session ht_drive_mc is the driver linked to the export
   gate. HT_DRIVE_SET_SOUND consequently requires ht_export_contract. *)
needs "../outer-proof/export_boot.ml";;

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

