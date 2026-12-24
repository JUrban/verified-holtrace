(* The d record uses the ordinary qualified decoder. It may add a
   variable even while a subset equation is awaiting its claim. *)
needs "../../proof/typed_pick.ml";;
needs "../../proof/outer_qspace.ml";;

let HT_TD_USER_RECORD = prove
 (`!ds tys tms db labels req policy xs tm.
    ALL (ht_type_ok (ht_arity ds)) tys /\
    ht_read_qualified (word 118) tys tms xs = SOME tm ==>
    ht_full_record policy (CONS 100 xs) (ds,tys,tms,db,labels,req) =
      SOME(ds,tys,CONS tm tms,db,labels,req)`,
  REWRITE_TAC[HT_READ_QUALIFIED;HT_QUALIFY_TAGS;GSYM ALL_EL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_INDEX o GEN_REWRITE_RULE I [HT_READ_INDEX]) THEN
  ASM_SIMP_TAC[ht_full_record;ht_kind;NOT_CONS_NIL;HD;TL;ht_full_term;ht_full_node;ht_bind;
    ht_wt;ht_user;typeof;ht_in_language;ARITH;CONS_11;MESON[] `!y:string. ?x. y = x`]);;

let ht_td_user_space = new_definition
 `ht_td_user_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    let writes = ht_writable layout callsp in
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_outer_qplace a bs pc layout callsp classes /\
    ht_td_slot_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 400),8)) writes`;;

let ht_td_user_body_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more fresh ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_user_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 100 /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more F (ds,tys,tms,db,labels,req) fresh s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let ht_td_term_link_tac =
  MP_TAC(SPECL (ht_td_args @ [`u:int64`;`input:byte list`] @ striplist dest_pair ht_td_st @
    [`s:x86state`]) HT_TD_LINK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (EVERY_TCL
    (map X_CHOOSE_THEN (ht_td_dir_args @ ht_td_types_args)) (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)))] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_static] o GEN_REWRITE_RULE I [ht_outer_base]);;

let ht_td_term_slot_tac writes =
  EXISTS_TAC (vsubst [`CONS tm (tms:term list)`,`tms:term list`] ht_td_st) THEN
  ASM_REWRITE_TAC[ht_td_step;HD;ARITH;ht_bind] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_returned]) THEN
  MATCH_MP_TAC(SPECL (ht_td_args @ ht_td_row @ ht_td_change_args @
    [writes;`tys:type list`;`CONS tm (tms:term list)`;`types:num->type->bool`]) HT_TD_SLOT) THEN
  ASM_REWRITE_TAC[ht_td_extend] THEN DISJ2_TAC THEN EXISTS_TAC `tm:term` THEN REWRITE_TAC[];;

let HT_TD_USER_BODY = prove
 (ht_td_user_body_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_user_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_slot_space]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_outer_qplace]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `val(c:byte) = 100`;ht_td_sp;ht_td_ra;
    ht_late_select;ht_late_hit;ht_outer_select;ht_td_flag;ARITH] o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  ht_td_term_link_tac THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL ([`pc+15185`;ht_td_call_sp;`word(pc+54):int64`;layout;`classes:int64`;
    `word_add u (word 1):int64`;`xs:byte list`;`tys:type list`;`tms:term list`] @
    ht_td_types_args) HT_OQ_VARIABLE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_OQ_SPACE THEN MAP_EVERY EXISTS_TAC
      [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y = x`] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = list_mk_comb(`ht_writable`,[layout;ht_td_call_sp]) in
  MP_TAC(SPECL (map (vsubst [`F`,`watch:bool`]) (ht_td_chosen_back_args w)) HT_TD_CHOSEN_BACK) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL [vsubst [ht_at_ctx,`ctx:int64`] `word_add ctx (word 400):int64`;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT) THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  MP_TAC(SPECL (striplist dest_pair ht_td_st @ [`(ht_task_policy job)`;`MAP val (xs:byte list)`;`tm:term`]) HT_TD_USER_RECORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN ht_td_term_slot_tac w);;

let ht_td_user_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_user_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 100 /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_USER_CASE = prove
 (ht_td_user_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_user_space]) THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
    FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  MATCH_MP_TAC (SPECL ht_td_call_args HT_TD_PICK) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TD_USER_BODY THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`fresh:int64`] THEN
  ASM_REWRITE_TAC[]);;
