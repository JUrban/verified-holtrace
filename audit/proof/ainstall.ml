(* The complete A payload. A nonzero return advances the actual
   live tables and refines the extended reference record transition. *)
needs "../../proof/ainstall_finish.ml";;

let ht_al_site = new_definition
 `ht_al_site (region:A->int64#num) names live scratch pc stack a bs tbl ctx layout
    cells ends room limit policy ds tys tms db buf arr k pin pins rs p q cap <=>
    ht_al_guard region names live scratch pc stack a bs tbl ctx layout
       cells ends room limit policy ds tys tms db buf arr k pin pins rs /\
    ht_al_tail_room pc stack ctx layout ds tms rs p q pin pins cap a bs buf k /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
      (ht_al_writes layout stack buf arr k p q)`;;

let ht_ainstall_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout
      cells ends room limit policy ds tys tms db buf arr k prior old pin pins rs p q mark cap labels req.
    ht_theory policy ds /\ ht_full_replaceable req /\ ht_indexed ds /\
    ht_names_ready ds (MAP SND (MAP FST pins)) /\
    ht_al_site region names live scratch pc stack a bs tbl ctx layout
       cells ends room limit policy ds tys tms db buf arr k pin pins rs p q cap ==>
    ensures x86
     (\s. ht_al_entry pc stack ra arr a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_known prior old layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s /\
          ht_aw_live ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64)) pin pins mark cap s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ht_al_success ctx layout policy ds tys tms db labels req
             prior old rs p q pin pins mark cap a bs s) /\
          ht_proof_store (FST layout) cells ends room limit tms db s)
     (ht_al_frame (ht_al_writes layout stack buf arr k p q))`;;

let HT_AL_JOIN_LAST = prove
 (`!pc stack ctx layout ds tms rs p q pin pins cap a bs buf k arr s t v.
    ht_al_tail_room pc stack ctx layout ds tms rs p q pin pins cap a bs buf k /\
    ht_al_frame (ht_al_check layout stack buf arr k) s t /\
    ht_al_frame (APPEND (ht_al_types layout stack) (ht_aw_writes ctx p q)) t v ==>
    ht_al_frame (ht_al_writes layout stack buf arr k p q) s v`,
  REWRITE_TAC[ht_al_tail_room;ht_al_room;ht_al_writes] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_AL_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (SUBST_ALL_TAC o check(fun h -> lhs(concl h) = `ctx:int64`)) THEN ASM_REWRITE_TAC[]);;

let ht_al_end_tac =
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_frame] o
    check (fun h -> rand(concl h) = `v:x86state` && rand(rator(concl h)) = `s:x86state`)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
   [vsubst [ht_at_ctx,`ctx:int64`] `ht_proof_regions ctx cells ends room limit`;
    `ht_al_writes layout stack buf arr k p q`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_STORE_FOOTPRINT];;

let HT_AINSTALL_MACHINE = prove
 (ht_ainstall_spec,
  REWRITE_TAC[ht_al_site;ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST ht_al_ptrs (SPEC_ALL HT_AL_GUARD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_live]) THEN
    HT_CHAIN_TAC(REWRITE_RULE[] (INST [`5`,`off:num`] (SPEC_ALL HT_AL_BAD))) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ht_al_frame (ht_al_writes layout stack buf arr k p q) s v` ASSUME_TAC THENL
     [REWRITE_TAC[ht_al_writes] THEN MATCH_MP_TAC HT_AL_DROP THEN MATCH_MP_TAC HT_AL_TAIL THEN
      EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ht_al_end_tac];ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_AL_FINISH) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HT_AL_JOIN_LAST) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  ht_al_end_tac);;
