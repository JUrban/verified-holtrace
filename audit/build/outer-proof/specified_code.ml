(* The specialized driver includes the export gate and the expected
   term comparator. The caller chooses the target, independently of bs. *)
needs "../outer-proof/export_code.ml";;
needs "../outer-proof/specified_contract.ml";;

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

