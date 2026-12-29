(* Bridge the outer calling convention to the record theorem. *)
needs "../../proof/ainstall_frame.ml";;

let ht_al_guard = new_definition
 `ht_al_guard (region:A->int64#num) names live scratch pc stack a bs tbl ctx layout
    cells ends room limit policy ds tys tms db buf arr k pin pins rs <=>
    ht_aj_gate region names live scratch ((pc+595)+339)
       (word_sub (word_sub stack (word 8)) (word 8)) a bs tbl ctx layout
       cells ends room limit policy ds tys tms db buf arr k /\
    ht_ck_clear (pc+595) (word_sub stack (word 8)) a bs tbl ctx layout buf arr k pin pins ds rs
      cells ends room limit /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,2899);(a,LENGTH bs);(tbl,512);(ctx,480)] /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_nm_writes stack) /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit) (ht_nm_writes stack) /\
    ht_al_clear pc stack ctx rs pin pins (ht_al_check layout stack buf arr k)`;;

let ht_al_check_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old pin pins rs p q mark cap labels req.
    ht_theory policy ds /\ ht_full_replaceable req /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_al_guard region names live scratch pc stack a bs tbl ctx layout
       cells ends room limit policy ds tys tms db buf arr k pin pins rs ==>
    ensures x86
     (\s. ht_al_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s /\
          ht_aw_live ctx ds tms prior rs p q pin pins mark cap s)
     (\s. read RIP s = word(pc+5) /\ read RSP s = stack /\
          ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s /\
          (read RAX s = word 0 \/ ht_ck_install layout prior old policy ds tys tms db labels req a bs buf k pins s))
     (ht_al_frame (ht_al_check layout stack buf arr k))`;;

let ht_al_live_tac ws s =
  MATCH_MP_TAC HT_AL_LIVE THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[] THEN
  TRY(REWRITE_TAC[ht_al_check;ht_al_types] THEN MATCH_MP_TAC HT_AL_PUSH THEN ASM_REWRITE_TAC[]);;

let HT_AL_GUARD = prove
 (ht_al_check_spec,
  REWRITE_TAC[ensures;ht_al_guard] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap s` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_entry]) THEN
    ASM_REWRITE_TAC[ht_al_live];ALL_TAC] THEN
  MP_TAC(INST [`LENGTH(tys:type list)`,`nt:num`;`LENGTH(tms:term list)`,`nm:num`;
      `LENGTH(db:((term list)#term)list)`,`nth:num`] (SPEC_ALL HT_AL_OPEN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_CK_PUSH)) THEN
  let ws = `ht_al_check layout stack buf arr k` in
  SUBGOAL_THEN `ht_al_live pc stack ra ctx ds tms prior rs p q pin pins mark cap t`
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_al_live;ht_aw_live]) THENL
   [ht_al_live_tac ws `s:x86state`;ALL_TAC] THEN
  MP_TAC(INST [`pc+595`,`pc:num`;`word_sub stack (word 8):int64`,`stack:int64`;
    `word(pc+5):int64`,`ra:int64`;`p:int64`,`base:int64`] (SPEC_ALL HT_ACHECK_RECORD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MATCH_MP_TAC HT_CK_KNOWN;MATCH_MP_TAC HT_CK_PROOF] THEN
    MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_al_frame (ht_al_check layout stack buf arr k) s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AL_CHECK THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[HT_NM_STACK] THEN
  ht_al_live_tac ws `s:x86state`);;
