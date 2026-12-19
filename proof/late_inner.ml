(* The linked checker can enter the t handler with no pending definition. *)
needs "../../proof/typed_inner.ml";;
needs "../../proof/late_body.ml";;

let ht_late_inner_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       st k fresh.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors ==>
    ht_i_t_contract pc (word_sub stack (word 24)) (FST layout)
      (ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
        (ht_ev_extra (ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh)
          (ht_drive_saved stack ra b x y))))
      (ht_ev_extra (ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh)
          (ht_drive_saved stack ra b x y))`;;

let HT_LATE_INNER = prove
 (ht_late_inner_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_config] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_LATE_LABELS THEN
  W(fun (_,w) ->
    let _,body = dest_exists w in
    let _,claim = dest_forall (fst(dest_conj body)) in
    let run = el 3 (snd(strip_comb claim)) in
    let keep = last (snd(strip_comb (rator run))) in
    EXISTS_TAC (list_mk_comb(`ht_ev_save`,
      [`pc:num`;ht_at_ctx;`lb:int64`;`lc:num`;`lh:int64`;`ids:int64`;keep]))) THEN
  REWRITE_TAC[ht_ev_run;LET_DEF;LET_END_DEF] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HT_LATE_RESTRICT THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_LATE_BODY) THEN
    MAP_EVERY EXISTS_TAC [`F`;`a:int64`;`bs:byte list`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sg_layout;ht_ev_layout;LET_DEF;LET_END_DEF] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_sg_layout`)) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (MATCH_ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_inner_safe_for;LET_DEF;LET_END_DEF] o
      MATCH_MP (SPEC_ALL HT_TD_INNER_SAFE));
    SIMP_TAC[ht_ev_save]]);;

let ht_late_route = new_definition
 `ht_late_route u pc stack ctx c xs more s <=>
    if val (c:byte) = 116 then
      ht_i_call (word_add u (word 1)) xs 116 pc stack ctx 54 s /\
      ht_tail_span (word_add u (word(2 + LENGTH xs))) more s
    else ht_export_route u pc stack ctx (SOME(c,xs,more)) s`;;

let ht_late_regular_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req fresh.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\ ~ht_declaration_opcode (val c) ==>
    hoare x86
     (\s. ht_late_route u pc (word_sub stack (word 24)) (FST layout) c xs more s /\
          ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
            u input (tys,tms,db,labels,ht_td_pending req) s /\
          ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
            (ds,tys,tms,db,labels,req) (val c) fresh s)
     (\t. ht_td_returned pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
            (word_add u (word(2 + LENGTH xs))) more t /\
          ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
            (ds,tys,tms,db,labels,req) (val c) fresh t /\
          (read RAX t = word 0 \/ ?post.
             ht_set_advance (CONS (val c) (MAP val xs)) (tys,tms,db,labels,ht_td_pending req) = SOME post /\
             ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
               (word_add u (word(2 + LENGTH xs))) more post t))`;;

let HT_LATE_REGULAR = prove
 (ht_late_regular_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(c:byte) = 116` THENL
   [ASM_REWRITE_TAC[ht_late_route];
    ASM_REWRITE_TAC[ht_late_route] THEN
    MATCH_MP_TAC (SPECL (ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st @ [`fresh:int64`]) HT_TD_REGULAR) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM (ASSUME_TAC o el 3 o CONJUNCTS o GEN_REWRITE_RULE I [ht_full_live]) THEN
  MP_TAC(SPECL (ht_td_args @ [ht_td_st;`116`;`fresh:int64`]) HT_LATE_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (MP_TAC o SPECL
    [ht_td_old;`input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] o
    REWRITE_RULE[ht_i_t_contract])] THEN
  ASM_REWRITE_TAC[ht_policy_live;ht_term_live;ht_policy_advance;HT_TD_RUN_EXTRA;ht_ev_extra;hoare] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN REWRITE_TAC[HT_TD_SPLIT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> MP_TAC(SPEC `s:x86state` h)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SPEC_TAC (`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_td_returned;ht_td_saved] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  EXISTS_TAC (mk_var("st'",type_of ht_td_old)) THEN ASM_REWRITE_TAC[]);;
