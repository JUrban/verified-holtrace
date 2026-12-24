(* The type builder reuses the call word. In particular it leaves the
   operator arity, predicate slot and all three name slices live. *)
needs "../../proof/ainstall_check.ml";;

let ht_al_room = new_definition
 `ht_al_room pc stack ctx layout rs pin pins a bs buf k <=>
    ctx = FST layout /\ ht_at_site layout (pc+189) (word_sub stack (word 8)) /\
    nonoverlapping (word_sub stack (word 8),8) (word pc,2899) /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_nm_writes stack) /\
    ht_al_clear pc stack ctx rs pin pins (ht_al_types layout stack) /\
    ALLPAIRS nonoverlapping [(a,LENGTH(bs:byte list));(buf,16*k)] (ht_al_types layout stack)`;;

let ht_al_built = new_definition
 `ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty s <=>
    ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
    read RBP s = word j /\ read R12 s = word(LENGTH vs) /\ read R13 s = buf /\
    (read RAX s = word 0 \/ ht_known (ht_at_ids prior idx (MAP Tyvar vs) ty s) old layout tys tms s)`;;

let ht_al_construct_spec =
 `!pc stack ra ctx layout ds tys tms prior old rs p q pin pins mark cap a bs buf k
       i zs name absn repn vs u j idx ty.
    ht_al_room pc stack ctx layout rs pin pins a bs buf k /\
    idx < 2 EXP 64 /\ ~(word idx:int64 = word 0) /\ ht_slot tys u ty /\
    i + LENGTH zs <= LENGTH bs /\ 3 + LENGTH vs <= k ==>
    ensures x86
     (\s. read RIP s = word(pc+5) /\ read RSP s = stack /\
          ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
          read RAX s = word idx /\ read R14 s = word u /\ read RBP s = word j /\
          read R12 s = word(LENGTH vs) /\ read R13 s = buf /\
          ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf s /\
          ht_known (ht_add_graph prior (val(read R11 s)) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)
     (\s. read RIP s = word(pc+15) /\ read RSP s = stack /\
          ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
          ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty s)
     (ht_al_frame (ht_al_types layout stack))`;;

let HT_AL_CONSTRUCT = prove
 (ht_al_construct_spec,
  REWRITE_TAC[ensures;ht_al_room] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_live]) THEN
  MP_TAC(INST [`read R11 s`,`args:int64`] (SPEC_ALL HT_AL_CALL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP HT_AL_CALL_FRAME)) THEN
  let ws = `ht_al_types layout stack` in
  SUBGOAL_THEN `ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap t`
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_al_live;ht_aw_live;ht_ck_tables]) THENL
   [ht_al_live_tac ws `s:x86state`;ALL_TAC] THEN
  MP_TAC(SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;`tys:type list`;`tms:term list`;
    `pc+189`;`word_sub stack (word 8):int64`;`word(pc+15):int64`;`ds:ht_entry list`;`rs:(int64#num)list`;
    `p:int64`;`mark:num`;`idx:num`;`read R11 s`;`u:num`;`MAP Tyvar vs`;`ty:type`] HT_ATYPES_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME(mk_eq(`ctx:int64`,ht_at_ctx))]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_CK_KNOWN THEN MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(INST [`v:x86state`,`u:x86state`] (SPEC_ALL HT_AL_TYPES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_al_built] THEN ONCE_REWRITE_TAC[HT_NM_STACK] THEN
  SUBGOAL_THEN `ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap v` ASSUME_TAC THENL
   [ht_al_live_tac ws `s:x86state`;ALL_TAC] THEN
  SUBGOAL_THEN `ht_ds_rows (word_add a (word i)) zs (ht_aj_fields name absn repn vs) buf v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AL_ROWS THEN MAP_EVERY EXISTS_TAC [`bs:byte list`;`k:num`;ws;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ASM_REWRITE_TAC[HT_NM_STACK]]);;

let HT_AL_INDEX = prove
 (`!ds name cap. LENGTH(ht_operators ds) <= cap /\ cap + 2 < 2 EXP 64 ==>
    ht_new_index ds name < 2 EXP 64 /\ ~(word(ht_new_index ds name):int64 = word 0)`,
  REWRITE_TAC[ht_new_index;HT_OI_COUNT;GSYM VAL_EQ_0;VAL_WORD;DIMINDEX_64] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 + LENGTH(FILTER ht_subset_entry ds) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
