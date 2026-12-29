(* The binding loop and comparator read the very same type dictionary. *)
needs "../outer-proof/trule_run.ml";;
needs "../outer-proof/svalidator.ml";;

let HT_TA_VAR = prove
 (`!names types k ty. ht_tykey names types k ty /\ word_ushr k 62 = word 1 ==>
    ht_typevar ty`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_TM_TYFIELDS) ASSUME_TAC) THEN
  STRUCT_CASES_TAC (ISPEC `ty:type` (cases "type")) THEN
  ASM_REWRITE_TAC[ht_tyshape;VAL_WORD_1;ht_typevar] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TA_READY = prove
 (`!nb tb wire names types named s tslots tys tws.
    ht_goal_graph nb tb wire names types named s /\
    ht_entries (ht_type_slot types) tys tws /\ ht_arena tslots tws s /\ LENGTH tys < 2 EXP 64
    ==> ht_tb_ready tb tslots types tys s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_goal_graph;ht_tb_ready] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`t:type`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 64` ASSUME_TAC THENL [ASM_MESON_TAC[ht_slot;LT_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `ht_type_slot types t (read (memory :> bytes64 (ht_cell tslots i)) s)` MP_TAC THENL
   [REWRITE_TAC[ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
    MAP_EVERY EXISTS_TAC [`tys:type list`;`tws:int64 list`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_type_slot] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `j < 2 EXP 64` ASSUME_TAC THENL
   [SUBGOAL_THEN `j <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_BOUND];ASM_ARITH_TAC];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`word j:int64`;`read (memory :> bytes64 (ht_key_addr tb (word j))) s`] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TA_VAR THEN MAP_EVERY EXISTS_TAC [`names:num->string->bool`;
      `types:num->type->bool`;`read (memory :> bytes64 (ht_key_addr tb (word j))) s`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_GRAPH_FETCH THEN
  MAP_EVERY EXISTS_TAC [`ks:int64 list`;`word j:int64`;`tb:int64`;`s:x86state`] THEN
  ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]);;

let HT_TA_TAIL = prove
 (`!pc s. bytes_loaded s (word pc) ht_trule_mc ==>
    bytes_loaded s (word(pc+405)) ht_scover_head /\
    bytes_loaded s (word((pc+405)+44)) ht_scompare_head /\
    bytes_loaded s (word(((pc+405)+44)+77)) ht_tmatch_mc`,
  REWRITE_TAC[HT_TRULE_BYTES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let step part offset =
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[GSYM ADD_ASSOC] o MATCH_MP
      (BYTES_LOADED_SUBPROGRAM_RULE ht_tclaim_mc part offset)) in
  step ht_scover_head 76 THEN step ht_scompare_head 120 THEN step ht_tmatch_mc 197 THEN
  RULE_ASSUM_TAC (CONV_RULE NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let ht_ta_table_spec =
 `!pc ctx slots cache base masks nodes named types p roots q cap tbl ks nb tb wire names s.
    bytes_loaded s (word pc) ht_trule_mc /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
    read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
    ht_mstore named types nodes ks q cap base tbl masks s /\ cap < 2 EXP 31 /\
    ht_goal_graph nb tb wire names types named s /\
    (!b l. roots b l ==> ht_sc_root slots cache nodes b l s)
    ==> ht_cv_data (pc+405) ctx slots cache base nodes p (HActT wire tb named types names []) roots s`;;

let HT_TA_TABLE = prove
 (ht_ta_table_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HT_TA_TAIL) THEN
  ASM_REWRITE_TAC[ht_cv_data;ht_sc_codes;ht_act_reads;ht_tm_reads;ht_tm_pairs] THEN
  UNDISCH_TAC `ht_goal_graph nb tb wire names types named s` THEN
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH] THEN
  DISCH_THEN(X_CHOOSE_THEN `ns:int64 list` (X_CHOOSE_THEN `ts:int64 list`
    (X_CHOOSE_THEN `ms:int64 list` STRIP_ASSUME_TAC))) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`q:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `val(i:int64)`;`a:ht_local`;`s:x86state`] HT_MCLOSE_READ) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN MESON_TAC[];
    MATCH_MP_TAC HT_GRAPH_FETCH THEN
    MAP_EVERY EXISTS_TAC [`ms:int64 list`;`i:int64`;`wire:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_GRAPH_FETCH THEN
    MAP_EVERY EXISTS_TAC [`ts:int64 list`;`i:int64`;`tb:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[]]);;
