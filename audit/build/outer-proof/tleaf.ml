(* The unchanged ground-type case and type-variable image search. *)
needs "../outer-proof/tcontinue.ml";;

let ht_tm_equal_spec =
 `!pc base wire tb nodes named types names p il w d a b l r.
    types (val a) l /\ types (val b) r ==>
    ht_tm_cmp pc base wire tb nodes named types names p il w d (ht_tm_go pc 551 a b) (l = r)`;;

let ht_tm_leaf_spec =
 `!pc base wire tb nodes named types names p il w d a b v r.
    types (val a) v /\ types (val b) r ==>
    ht_tm_cmp pc base wire tb nodes named types names p il w d
       (ht_tm_go pc 522 a b) (REV_ASSOCD v il v = r)`;;

let HT_TM_EQUAL = prove
 (ht_tm_equal_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tm_cmp;ht_tm_go] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_tm_state_tac `ht_tm_state pc base wire tb nodes named types names p il w d s` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`a:int64`;`b:int64`] HT_TM_SAME) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ht_tm_rd_tac o MATCH_MP HT_SM_SAVED)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_tm_finish] THEN DISJ2_TAC THEN CONJ_TAC THENL
   [ht_tm_resume_tac `d:num` `d:num` `s:x86state`;ASM_MESON_TAC[ht_codes]]);;

let HT_TM_LEAF = prove
 (ht_tm_leaf_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tm_cmp;ht_tm_go] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_tm_state_tac `ht_tm_state pc base wire tb nodes named types names p il w d s` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`word(LENGTH(il:(type#type)list)):int64`;
    `a:int64`;`b:int64`] HT_TM_INIT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC(MATCH_MP HT_SM_SAVED th))) THEN
  MP_TAC(SPECL [`il:(type#type)list`;`pc:num`;`types:num->type->bool`;
      `read memory s`;`p:int64`;`a:int64`;`b:int64`;`v:type`] HT_TM_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_tmatch_mc` THEN
    UNDISCH_TAC `ht_sm_saved s u` THEN REWRITE_TAC[ht_sm_saved] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  ht_tm_rd_tac (MATCH_MP HT_SM_COMPOSE
    (CONJ (ASSUME `ht_sm_saved s u`) (ASSUME `ht_sm_saved u t`))) THEN
  MP_TAC(SPECL (ht_tm_args @ [`d:num`;`read R9 t`;`b:int64`;
      `REV_ASSOCD (v:type) il v`;`r:type`]) HT_TM_EQUAL) THEN REWRITE_TAC[ht_tm_cmp;ht_tm_go] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_tm_go];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ht_tm_resume_tac `d:num` `d:num` `s:x86state`;ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
