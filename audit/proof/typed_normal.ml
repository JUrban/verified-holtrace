(* The remaining records include malformed and unknown tags. Success
   must still be a step of the reference checker. *)
needs "../../proof/typed_requeue.ml";;
needs "../../proof/typed_cases.ml";;

let ht_td_normal_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req fresh s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary (val c) req /\ ht_td_admissible (ds,tys,tms,db,labels,req) /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more F (ds,tys,tms,db,labels,req) fresh s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_NORMAL_BODY = prove
 (ht_td_normal_body_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_ordinary]) THEN
  MP_TAC(SPECL ([`pc:num`;ht_td_ret;ht_at_ctx;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`;
    `ds:ht_entry list`;`req:ht_request`;`fresh:int64`;`s:x86state`]) HT_TD_SELECT_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[] o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  MP_TAC(SPECL (ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st @ [`fresh:int64`]) HT_LATE_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[ht_td_saved];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_saved]) THEN
  MATCH_MP_TAC(SPECL ht_td_shared_post_args HT_TD_SHARED_POST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM (X_CHOOSE_THEN (mk_var("post",type_of ht_td_old)) STRIP_ASSUME_TAC o
    REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  EXISTS_TAC (mk_var("post",type_of ht_td_old)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(SPECL ht_td_requeue_args HT_TD_REQUEUE) THEN ASM_REWRITE_TAC[]);;

let ht_td_normal_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary (val c) req /\ ht_td_admissible (ds,tys,tms,db,labels,req) /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_NORMAL_CASE = prove
 (ht_td_normal_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_ordinary_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_declaration_opcode;DE_MORGAN_THM] o
    GEN_REWRITE_RULE I [ht_td_ordinary]) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_arrived]) THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
    MATCH_MP_TAC HT_TD_ORDINARY_WATCH THEN MAP_EVERY EXISTS_TAC
     [`pc:num`;ht_td_ret;ht_at_ctx;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`;
      `ds:ht_entry list`;`req:ht_request`;`s:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (SPECL ht_td_call_args HT_TD_PICK) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`fresh:int64`;`t:x86state`] THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TD_NORMAL_BODY THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`fresh:int64`] THEN
  ASM_REWRITE_TAC[]);;

let HT_TD_ALL_CASES =
  let base = SPEC_ALL HT_TD_REDUCED in
  let cases,post = dest_imp(concl base) in
  let call = INST [`pc+114`,`pc:num`] (SPECL ht_td_call_args HT_TD_NORMAL_CASE) in
  let space = el 2 (conjuncts(fst(dest_imp(concl call)))) in
  let inputs = butlast(conjuncts cases) @ [space] in
  prove(list_mk_forall(ht_td_args,mk_imp(list_mk_conj inputs,post)),
    REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
    MATCH_MP_TAC base THEN REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    REWRITE_TAC[ht_td_open_cases] THEN
    MAP_EVERY X_GEN_TAC (snd(chop_list (length ht_td_args) ht_td_call_args)) THEN
    DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
    MATCH_MP_TAC call THEN REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    FIRST_ASSUM (MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[ht_td_ordinary;ht_td_decl;ht_declaration_opcode] THEN MESON_TAC[]);;
