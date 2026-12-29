(* The D record changes the pending request, with no change to the
   history, term slots, archive or manifest. *)
needs "../../proof/typed_transition.ml";;
needs "../../proof/typed_d.ml";;

let ht_td_d_writes = new_definition
 `ht_td_d_writes stack ctx =
    [(word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 8):int64,8);
     (word_add ctx (word 392),8);(word_add ctx (word 400),8)]`;;

let ht_td_d_space = new_definition
 `ht_td_d_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let ctx = FST layout in
    let writes = ht_td_d_writes stack ctx in
    ht_tg_d_room (pc+18763) (word_sub (word_sub stack (word 24)) (word 8)) ctx a bs classes /\
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes`;;

let HT_TD_D_ROOM = prove
 (`!pc stack ctx a bs tbl u input c xs more.
    ht_tg_d_room pc stack ctx a bs tbl /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more)
    ==> ht_tg_d_room pc stack ctx (word_add u (word 1)) xs tbl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tg_d_room;ALL;ht_outer_suffix;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  STRIP_TAC THEN UNDISCH_TAC `bs:byte list = APPEND pre input` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `input:byte list = APPEND (CONS c xs) (CONS (word 10) more)` THEN
  DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_TD_D_REQUEST = prove
 (`!ds tys tms db labels req args next s ctx.
    ht_full_record (ht_task_policy job) (CONS 68 args) (ds,tys,tms,db,labels,req) =
      SOME(ds,tys,tms,db,labels,next) /\ ht_dr_pending ctx ds next s ==>
    ht_td_pending req = NONE /\ ht_td_pending next = NONE /\ ht_td_last ds next`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_LAST_SUBSET) THEN
  SUBGOAL_THEN `ht_td_pending next = NONE` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_dr_pending]) THEN
    ASM_REWRITE_TAC[ht_dr_request;ht_td_pending];ALL_TAC] THEN
  SUBGOAL_THEN `ht_full_replaceable req` ASSUME_TAC THENL
   [ASM_CASES_TAC `ht_full_replaceable req` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_full_record;NOT_CONS_NIL;ht_kind;HD;TL;ARITH_EQ;
      ASSUME `~ht_full_replaceable req`;option_DISTINCT]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_dr_request;ht_td_pending] THEN
  MP_TAC(SPEC `req:ht_request` (cases "ht_request")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_full_replaceable]) THEN ASM_REWRITE_TAC[ht_td_pending] THEN
  ASM_MESON_TAC[]);;

let HT_TD_RUN_CURSOR = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input c xs more st s.
    ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input st s ==>
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       (word_add u (word(2 + LENGTH xs))) more st s`,
  REPLICATE_TAC (length ht_td_shared + 5) GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM;HT_TD_SPLIT;
    HT_OUTER_VIEW] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_OUTER_CURSOR (CONJ h k))))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ps:(num#num)list` THEN ASM_REWRITE_TAC[]);;

let HT_TD_D_STATUS = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input tys tms db labels ds next s.
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,NONE) s /\ ht_dr_pending (FST layout) ds next s ==>
    ht_tg_status (FST layout) ds next s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_stash;option_DISTINCT] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_stash`)) THEN
  ASM_REWRITE_TAC[ht_tg_status;LET_DEF;LET_END_DEF]);;

let ht_td_d_update_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req s t next.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_d_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_protected (ht_td_d_writes stack (FST layout)) s t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc /\
    ht_full_record (ht_task_policy job) (CONS 68 (MAP val xs)) (ds,tys,tms,db,labels,req) =
      SOME(ds,tys,tms,db,labels,next) /\ ht_dr_pending (FST layout) ds next t ==>
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       (word_add u (word(2 + LENGTH xs))) more (ds,tys,tms,db,labels,next) t`;;

let HT_TD_D_UPDATE = prove
 (ht_td_d_update_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_d_space;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_D_REQUEST (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  let w = mk_comb(mk_comb(`ht_td_d_writes`,`stack:int64`),ht_at_ctx) in
  MP_TAC(SPECL (ht_td_shared @ [`u:int64`;`input:byte list`;ht_outer_st;`s:x86state`;`t:x86state`;w])
    HT_TD_RUN_KEEP |> INST [`labels:(num list)list`,`ns:(num list)list`;
      `ht_td_pending req`,`pending:ht_rule option`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ht_td_pending req = NONE`]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> ASSUME_TAC(MATCH_MP HT_TD_RUN_CURSOR (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> ASSUME_TAC(MATCH_MP HT_TD_D_STATUS (CONJ h k)))) THEN
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL ((map (fun i -> el i ht_td_args) ([0;1;2;4] @ (23--33))) @
    [ht_td_st;`s:x86state`;`t:x86state`;w]) HT_TD_EXTRA_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_SIMP_TAC[ht_td_extra]]);;

let ht_td_d_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_d_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 68 /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_D_CASE = prove
 (ht_td_d_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ARITH] o MATCH_MP HT_LATE_SLOW) THEN
  SUBGOAL_THEN `read RIP s = word(pc+18763)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_d_space;LET_DEF;LET_END_DEF] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_td_d_space`)) THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  MP_TAC(SPECL ([`pc+18763`;ht_td_call_sp;`word(pc+54):int64`;ht_at_ctx;`classes:int64`;
    `word_add u (word 1):int64`;`xs:byte list`;`(ht_task_policy job)`] @ striplist dest_pair ht_td_st)
    HT_TG_D_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_D_ROOM THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN
    ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~watch`;ASSUME `val(c:byte) = 68`;ht_td_sp;ht_td_ra]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_tg_d_effect;
    WORD_RULE `word_add (word_sub x y) y = x`] THEN
  DISCH_THEN(fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = mk_comb(mk_comb(`ht_td_d_writes`,`stack:int64`),ht_at_ctx) in
  SUBGOAL_THEN (list_mk_comb(`ht_protected`,[w;`s:x86state`;`t:x86state`])) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_td_d_writes];ALL_TAC] THEN
  MP_TAC(SPECL (ht_td_back_args w) HT_TD_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT) THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC (vsubst [`next:ht_request`,`req:ht_request`] ht_td_st) THEN
  ASM_REWRITE_TAC[ht_td_step;HD;ARITH;ht_bind] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_returned]) THEN
  MATCH_MP_TAC(SPECL (ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st @
    [`s:x86state`;`t:x86state`;`next:ht_request`]) HT_TD_D_UPDATE) THEN
  ASM_REWRITE_TAC[]);;
