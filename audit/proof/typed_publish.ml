(* Publishing a declaration fact grows the existing archive by one
   singleton and clears both pending flags. The x86 cursor increases
   by one record for t and by two for the special X,t sequence. *)
needs "../../proof/typed_monitor_return.ml";;
needs "../../proof/outer_archive.ml";;

let ht_td_publish_clear = new_definition
 `ht_td_publish_clear a bs pc stack layout classes pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes <=>
    let ctx = FST layout in
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_base_clear pc stack ctx classes base cap lb lc lh ids writes /\
    ht_link_clear pool layout writes /\ ht_sg_clear ctx ptr ws writes /\
    ALL (nonoverlapping (word_add ctx (word 152),8)) writes /\
    ALL (nonoverlapping (word_add ctx (word 184),32)) writes /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes`;;

let ht_td_publish_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input ds tys tms db labels req s t writes v tail used tm.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_publish_clear a bs pc stack layout classes pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ht_outer_suffix a bs v tail /\
    ht_outer_cursor stack layout classes cells ends room limit pool base cap lb lc lh ids v tail /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_td_pending req = NONE /\ ht_protected writes s t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc /\
    used < room /\ LENGTH db < limit /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) t = word(SUC(LENGTH db)) /\
    read (memory :> bytes64 (word_add (FST layout) (word 392))) t = word 0 /\
    ht_archive cells ends (SUC used) tms (CONS ([],tm) db) t ==>
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       v tail (ds,tys,tms,CONS ([],tm) db,labels,HIdle) t`;;

let HT_TD_PUBLISH = prove
 (ht_td_publish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_publish_clear;LET_DEF;LET_END_DEF;HT_TD_SPLIT;HT_OUTER_VIEW] THEN
  STRIP_TAC THEN
  let w = `writes:(int64#num)list` and s = `s:x86state` and t = `t:x86state` in
  MP_TAC(SPECL (ht_td_extra_args @ [ht_td_st;s;t;w]) HT_TD_EXTRA_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra])] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ht_td_pending req = NONE`]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_stash;option_DISTINCT] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_stash`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_proof_store]) THEN
  MP_TAC(SPECL ([ht_at_ctx] @ ht_td_parts [6;7;8;9] @ [w;s;t]) HT_OUTER_HEADER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 152):int64`;w;s;t] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `SUC(LENGTH(db:(term list#term)list)) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ARITH_RULE `2 EXP 61 < 2 EXP 64`) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[HT_TD_SPLIT;HT_OUTER_VIEW;ht_td_pending;
    ht_tg_status;LET_DEF;LET_END_DEF;ht_td_extra;ht_td_last;distinctness "ht_request"] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ht_proof_store;LENGTH;LE_SUC_LT] THEN
    EXISTS_TAC `SUC used` THEN ASM_REWRITE_TAC[LE_SUC_LT];
    UNDISCH_THEN `ps:(num#num)list = []` SUBST_ALL_TAC THEN
    EXISTS_TAC `[]:(num#num)list` THEN ASM_REWRITE_TAC[ht_stash;LENGTH] THEN
    MATCH_MP_TAC HT_OUTER_BASE_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SG_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[]]);;
