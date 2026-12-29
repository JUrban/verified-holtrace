(* The ordinary checker changes the pending opcode and the archive
   count. Recover the extended request from the checked transition. *)
needs "../../proof/late_inner.ml";;

let HT_TD_WAIT = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input tys tms db labels pending s.
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,pending) s ==>
    (read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 <=> pending = NONE)`,
  REPEAT GEN_TAC THEN DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH o
    CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (MATCH_ACCEPT_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT));;

let HT_TD_WAIT_UPDATE = prove
 (`!ctx ds req req' k fresh s t.
    ht_td_request_after k fresh req req' /\
    (ht_td_flag k fresh = fresh ==> ht_tg_status ctx ds req s) /\
    (read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 <=> ht_td_pending req = NONE) /\
    (read (memory :> bytes64 (word_add ctx (word 152))) t = word 0 <=> ht_td_pending req' = NONE) /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = ht_td_flag k fresh /\
    read (memory :> bytes64 (word_add ctx (word 392))) t = ht_td_flag k fresh ==>
    ht_tg_status ctx ds req' t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_request_after;ht_tg_status;LET_DEF;LET_END_DEF;ht_dr_pending] THEN
  STRIP_TAC THENL
   [SUBST_ALL_TAC (ASSUME `req':ht_request = req`) THEN SUBST_ALL_TAC (ASSUME `k = 47`) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_td_flag;ARITH]) THEN
    FIRST_X_ASSUM (MP_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[ht_td_flag;ARITH];
    ASM_REWRITE_TAC[ht_td_pending];
    ASM_REWRITE_TAC[ht_td_pending;option_DISTINCT] THEN MESON_TAC[]]);;

let HT_TD_EXTRA_UPDATE = prove
 (`!a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       ds tys tms db labels req db' labels' req' k fresh t.
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors (ds,tys,tms,db,labels,req) t /\
    ht_td_request_after k fresh req req' ==>
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
      (ds,tys,tms,db',labels',req') t`,
  REWRITE_TAC[ht_td_extra;ht_td_request_after;ht_td_last] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[distinctness "ht_request"]);;

let HT_TD_ORDINARY_ZERO = prove
 (`!ctx ds req fresh s.
    ~ht_td_law req /\ ~ht_td_definition req /\ ht_tg_status ctx ds req s /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = fresh ==>
    fresh = word 0`,
  MESON_TAC[HT_TD_DEFINITION]);;

let HT_TD_ORDINARY_WATCH = prove
 (`!pc stack ctx u c xs more watch ds req s.
    ht_td_ordinary (val c) req /\ ht_td_landing pc stack ctx u c xs more watch s /\
    ht_tg_status ctx ds req s ==> ~watch`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_ordinary] THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(c:byte) = 116` THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_landing]) THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add ctx (word 392))) s = word 0` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_TD_ORDINARY_ZERO THEN MAP_EVERY EXISTS_TAC
       [`ctx:int64`;`ds:ht_entry list`;`req:ht_request`;`s:x86state`] THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM (MP_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `watch:bool`)) THEN
      ASM_REWRITE_TAC[ht_an_watch] THEN CONV_TAC WORD_REDUCE_CONV THEN SIMP_TAC[ARITH]];ASM_MESON_TAC[HT_TD_UNWATCHED]]);;

let HT_TD_SELECT_REGULAR = prove
 (`!pc stack ctx u c xs more ds req fresh s.
    ht_td_ordinary (val c) req /\ bytes_loaded s (word pc) ht_drive_mc /\
    ht_td_chosen pc stack ctx u c xs more F ds req fresh s ==>
    (val c = 116 ==> fresh = word 0) /\
    ht_late_route u pc stack ctx c xs more s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_ordinary;ht_td_chosen;ht_td_sp;ht_td_ra;
    ht_declaration_opcode;DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(c:byte) = 116 ==> fresh:int64 = word 0` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HT_TD_ORDINARY_ZERO THEN MAP_EVERY EXISTS_TAC
     [`ctx:int64`;`ds:ht_entry list`;`req:ht_request`;`s:x86state`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val(c:byte) = 116`;ht_td_flag;ARITH]) THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `val(c:byte) = 116` THENL
     [SUBGOAL_THEN `fresh:int64 = word 0` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      ASM_REWRITE_TAC[ht_late_route;ht_late_hit;ht_late_select;ht_i_call;ht_tail_span;ARITH];
      ASM_REWRITE_TAC[ht_late_route;ht_late_hit;ht_late_select;ht_export_route;ht_export_call;
        FST;SND;ht_outer_select;HT_OUTER_C_OFFSET]]]);;

let ht_td_requeue_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req fresh s t post.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary (val c) req /\ ht_td_admissible (ds,tys,tms,db,labels,req) /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more F (ds,tys,tms,db,labels,req) fresh s /\
    ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) (val c) fresh t /\
    ht_set_advance (CONS (val c) (MAP val xs)) (tys,tms,db,labels,ht_td_pending req) = SOME post /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       (word_add u (word(2 + LENGTH xs))) more post t /\
    ht_overlay_filter (val c) post ==>
    ?st'. ht_td_step (ht_task_policy job) (CONS (val c) (MAP val xs)) (ds,tys,tms,db,labels,req) = SOME st' /\
          ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
           ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
           (word_add u (word(2 + LENGTH xs))) more st' t`;;

let ht_td_requeue_args = ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st @
  [`fresh:int64`;`s:x86state`;`t:x86state`;mk_var("post",type_of ht_td_old)];;

let HT_TD_REQUEUE = prove
 (ht_td_requeue_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_saved]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_WAIT) THEN
  MP_TAC(SPECL ([`pc:num`;ht_td_ret;ht_at_ctx;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`;
    `ds:ht_entry list`;`req:ht_request`;`fresh:int64`;`s:x86state`]) HT_TD_SELECT_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  MP_TAC(SPECL ([`val(c:byte)`;`MAP val (xs:byte list)`;`fresh:int64`] @ striplist dest_pair ht_td_st @
    [mk_var("post",type_of ht_td_old)]) HT_TD_ORDINARY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN (X_CHOOSE_THEN `db':(term list#term)list` (X_CHOOSE_THEN `labels':(num list)list`
       (X_CHOOSE_THEN `req':ht_request` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))))] THEN
  EXISTS_TAC `ds:ht_entry list,tys:type list,tms:term list,db':(term list#term)list,
    labels':(num list)list,req':ht_request` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_EXTRA_UPDATE THEN MAP_EVERY EXISTS_TAC
     [`db:(term list#term)list`;`labels:(num list)list`;`req:ht_request`;`val(c:byte)`;`fresh:int64`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_WAIT_UPDATE THEN MAP_EVERY EXISTS_TAC
     [`req:ht_request`;`val(c:byte)`;`fresh:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_TD_WAIT)]);;
