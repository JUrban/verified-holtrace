(* The comparison's subroutines, slot table, keys and masks all
   follow from the same code and live projection store. *)
needs "../outer-proof/sarchive.ml";;

let HT_SA_TAIL = prove
 (`!pc s. bytes_loaded s (word pc) ht_srule_mc ==>
    bytes_loaded s (word(pc+435)) ht_scover_head /\
    bytes_loaded s (word((pc+435)+44)) ht_scompare_head /\
    bytes_loaded s (word(((pc+435)+44)+77)) ht_smatch_mc`,
  REWRITE_TAC[HT_SRULE_BYTES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let step code part offset =
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[GSYM ADD_ASSOC] o MATCH_MP
      (BYTES_LOADED_SUBPROGRAM_RULE code part offset)) in
  step ht_sclaim_mc ht_scover_head 76 THEN
  step ht_sclaim_mc ht_scompare_head 120 THEN
  step ht_sclaim_mc ht_smatch_mc 197 THEN
  RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let ht_sa_table_spec =
 `!pc ctx slots cache base masks nodes named types p roots q cap tbl ks s.
    bytes_loaded s (word pc) ht_srule_mc /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
    read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
    ht_mstore named types nodes ks q cap base tbl masks s /\ cap < 2 EXP 31 /\
    (!b l. roots b l ==> ht_sc_root slots cache nodes b l s)
    ==> ht_cv_data (pc+435) ctx slots cache base nodes p (HActS masks named types []) roots s`;;

let HT_SA_TABLE = prove
 (ht_sa_table_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HT_SA_TAIL) THEN
  ASM_REWRITE_TAC[ht_cv_data;ht_sc_codes;ht_act_reads;ht_sm_reads;ht_sm_pairs] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`q:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `val(i:int64)`;`a:ht_local`;`s:x86state`] HT_MCLOSE_READ) THEN
  ASM_REWRITE_TAC[WORD_VAL] THEN MESON_TAC[]);;

let ht_sa_copy_spec =
 `!named names types nodes ts ks cache wire p cap base tbl masks s f g m.
    ht_project_live p cap base tbl masks cache wire named types ts nodes ks (LENGTH ts) s /\
    ht_dag names types named ts /\ cap < 2 EXP 31 /\
    ht_encoded named cache m f g /\ ht_sl_codes named nodes f ==>
    ht_encoded named cache (read memory s) f g`;;

let HT_SA_LIVE_CODES = prove
 (`!p cap base tbl masks cache wire named types ts nodes ks n s.
    ht_project_live p cap base tbl masks cache wire named types ts nodes ks n s
    ==> ht_codes nodes`,
  SIMP_TAC[ht_project_live;ht_mstore;ht_graph]);;

let HT_SA_COPY = prove
 (ht_sa_copy_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_encoded;ht_sl_codes] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN X_GEN_TAC `a:term` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL HT_SB_CACHE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_codes] o MATCH_MP HT_SA_LIVE_CODES) THEN
  CONJ_TAC THENL [REWRITE_TAC[GSYM VAL_EQ];ALL_TAC] THEN ASM_MESON_TAC[]);;
