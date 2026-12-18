(* The caller selects the companion and a single term slot. The
   successful claim is exactly the corresponding declaration fact. *)
needs "../../proof/bijclaim_store.ml";;

let ht_bj_fact = new_definition
 `ht_bj_fact rep k a b params pred =
     if rep then SND(ht_bijections k a b params pred)
            else FST(ht_bijections k a b params pred)`;;

let HT_BJ_FACT = prove
 (`!rep k a b params pred tm n ds policy db.
    MEM (HSubset n k a b params pred) ds /\ ht_wt tm /\ tm = ht_bj_fact rep k a b params pred ==>
    ht_full_claim policy ds db (HIntroduce (HSubset n k a b params pred)
       (ht_bj_fact rep k a b params pred)) [] tm`,
  REWRITE_TAC[ht_full_claim;ht_matches;ALL;ht_unique_hyps;ht_entry_facts] THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `rep:bool` THEN REWRITE_TAC[ht_bj_fact;MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ACONV_REFL;ht_bijections;LET_DEF;LET_END_DEF;FST;SND;
    equation;typeof;codomain]);;

let HT_BJ_WT = prove
 (`!pc stack ra ctx nb tb mb names types nodes q rs a b atype rtype pred s id tm.
    ht_bj_ready pc stack ra ctx nb tb mb names types nodes q rs a b atype rtype pred s /\
    nodes (val(id:int64)) tm ==> ht_wt tm`,
  REWRITE_TAC[ht_bj_ready] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BW_VIEW) THEN
  MP_TAC(INST [`read (memory :> bytes64 (ht_key_addr mb id)) s`,`k:int64`;`tm:term`,`t:term`]
    (SPEC_ALL HT_VIEW_KEY)) THEN ASM_REWRITE_TAC[ht_key] THEN SIMP_TAC[]);;

let ht_bijclaim_spec =
 `!pc stack ra layout rs q n k a b params pred prior old us vs i tm rep ds policy db.
    ht_bj_space pc stack layout rs /\ ht_slot vs i tm /\ MEM (HSubset n k a b params pred) ds ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijclaim_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read R14 s = q /\ read RCX s = (if rep then word 1 else word 0) /\
          read RAX s = ht_bj_tm (FST layout) i s /\ ht_known prior old layout us vs s /\
          ht_bij_row rs prior vs q (HSubset n k a b params pred) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            tm = ht_bj_fact rep k a b params pred /\
            ht_full_claim policy ds db (HIntroduce (HSubset n k a b params pred)
                (ht_bj_fact rep k a b params pred)) [] tm))
     (ht_bc_frame stack)`;;

let HT_BIJCLAIM_MACHINE = prove
 (ht_bijclaim_spec,
  REWRITE_TAC[ensures;HT_KNOWN_LIVE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_BJ_READY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let packed = vsubst [ht_at_ctx,`ctx:int64`] `ht_bj_tm ctx i s` in
  let args = [ht_at_ctx,`ctx:int64`;`ht_tyapp k (MAP Tyvar params)`,`atype:type`;
              `domain (typeof pred)`,`rtype:type`] in
  SUBGOAL_THEN `ht_wt tm` ASSUME_TAC THENL
   [MATCH_MP_TAC(INST ((mk_comb(mk_comb(`word_ushr:int64->num->int64`,packed),`32`),`id:int64`)::args)
       (SPEC_ALL HT_BJ_WT)) THEN ASM_SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(INST ((packed,`packed:int64`)::args) (SPEC_ALL HT_BJ_RUN)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `tm = ht_bj_fact rep k a b params pred` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_bj_fact;HT_BJ_LAWS;LET_DEF;LET_END_DEF;FST;SND];ALL_TAC] THEN
  MP_TAC(SPEC_ALL HT_BJ_FACT) THEN ASM_REWRITE_TAC[ht_bj_fact;HT_BJ_LAWS;LET_DEF;LET_END_DEF;FST;SND]);;
