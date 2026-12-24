(* The t transition for a pending subset law, including a possible
   visit to the declaration monitor on the second law. *)
needs "../../proof/typed_publish.ml";;
needs "../../proof/typed_t.ml";;

let ht_td_law = new_definition
 `ht_td_law req <=> ?d tm. req = HIntroduce d tm /\ ht_subset_entry d`;;

let HT_TD_LAW = prove
 (`!ctx ds req s. ht_tg_status ctx ds req s ==>
    (ht_td_law req <=> ht_dr_pending ctx ds req s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tg_status;LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[ht_td_law] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o concl)) THEN
    REPEAT (FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o concl))) THEN
    REPEAT (FIRST_X_ASSUM (MP_TAC o check (is_cond o concl)) THEN COND_CASES_TAC THEN STRIP_TAC) THEN
    ASM_MESON_TAC[distinctness "ht_request";injectivity "ht_request";ht_subset_entry];
    REWRITE_TAC[ht_dr_pending;ht_td_law;ht_dr_request] THEN MESON_TAC[HT_DR_MEMBER]]);;

let HT_TD_LAW_FACT = prove
 (`!pc stack ctx u c xs more watch s ds req tm.
    ht_td_landing pc stack ctx u c xs more watch s /\
    val c = 116 /\ ht_dr_pending ctx ds req s /\ ht_exact_claim ds req tm ==>
    (watch ==> ?d. MEM d ds /\ tm = ht_anchor_fact d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_landing;ht_an_watch;ht_dr_pending;ht_exact_claim] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN
    (REPEAT_TCL CHOOSE_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DR_MEMBER) THEN
  SUBGOAL_THEN `rep:bool` ASSUME_TAC THENL
   [ASM_CASES_TAC `rep:bool` THEN ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~rep`]) THEN
    RULE_ASSUM_TAC (CONV_RULE WORD_REDUCE_CONV) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  EXISTS_TAC `d:ht_entry` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tm = HD(TL(ht_entry_facts d))` SUBST1_TAC THENL
   [ASM_MESON_TAC[ht_dr_request;injectivity "ht_request"];ALL_TAC] THEN
  UNDISCH_TAC `ht_subset_entry d` THEN SPEC_TAC(`d:ht_entry`,`d:ht_entry`) THEN
  MATCH_MP_TAC ht_entry_INDUCT THEN REWRITE_TAC[ht_subset_entry;ht_entry_facts;ht_anchor_fact;TL;HD]);;

let ht_td_law_writes = new_definition
 `ht_td_law_writes stack ctx cells ends room limit watch =
    let sp = ht_td_sp watch (word_sub stack (word 24)) in
    [(word_add ctx (word 400):int64,8);(word_sub sp (word 56),56);
     (word_add ctx (word 176),8);(word_add ctx (word 392),8);
     (cells:int64,8*room);(ends:int64,8*(limit+1))]`;;

let ht_td_law_space = new_definition
 `ht_td_law_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    !watch. let ctx = FST layout in
       let writes = ht_td_law_writes stack ctx cells ends room limit watch in
       ht_tg_t_site (pc+18763) (ht_td_sp watch (word_sub stack (word 24))) layout
         (ht_td_arrays a bs ind opbase bijbase size) cells ends room limit a bs classes /\
       ht_td_publish_clear a bs pc stack layout classes pool base cap lb lc lh ids
         ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes /\
       ALL (nonoverlapping (word_add ctx (word 504),8)) writes /\
       (watch ==> ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes)`;;

let HT_TD_LAW_ROOM = prove
 (`!pc stack layout cells ends room limit a bs tbl ind opbase bijbase size ds p q rs u input c xs more.
    ht_tg_t_site pc stack layout (ht_td_arrays a bs ind opbase bijbase size)
      cells ends room limit a bs tbl /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) ==>
    ht_tg_t_site pc stack layout rs cells ends room limit (word_add u (word 1)) xs tbl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tg_t_site;ht_tg_t_clear;ht_bp_site;ht_bp_clear;ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC HT_TD_SPAN_CLEAR THEN
          MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`ind:int64`;`opbase:int64`;`bijbase:int64`;
            `size:num`;`ds:ht_entry list`;`p:int64`;`q:int64`] THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC HT_TD_ARGS_WORD THEN
          MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN
          ASM_REWRITE_TAC[];
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN MATCH_MP_TAC HT_TD_ARGS_WORD THEN
          MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN
          ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]);;

let ht_td_law_w = list_mk_comb(`ht_td_law_writes`,
  [`stack:int64`;ht_at_ctx] @ ht_td_parts [6;7;8;9] @ [`watch:bool`]);;

let ht_td_law_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_law_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    (val c = 116 /\ ht_td_law req) /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_LAW_CASE = prove
 (ht_td_law_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_COUNTS (CONJ h k)))) THEN
  FIRST_ASSUM (ASSUME_TAC o (fun h -> EQ_MP h (ASSUME `ht_td_law req`)) o MATCH_MP HT_TD_LAW) THEN
  SUBGOAL_THEN `read RIP s = word(pc+18763)` ASSUME_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP HT_LATE_SLOW) THEN ASM_REWRITE_TAC[ARITH] THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
      ASSUME_TAC(CONJUNCT1(MATCH_MP HT_TG_STATUS (CONJ h k))))) THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (MP_TAC o EQ_MP h)) THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ht_td_pending req = NONE` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_law]) THEN ASM_REWRITE_TAC[ht_td_pending];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_book]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aw_live]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_proof_store]) THEN
  FIRST_ASSUM (fun h -> let th = GEN_REWRITE_RULE I [ht_td_law_space] h in
    ASSUME_TAC(CONJUNCT1 th) THEN STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
     (SPEC `watch:bool` (CONJUNCT2 th)))) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o
    GEN_REWRITE_RULE I [ht_td_publish_clear]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o
    CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_OUTER_CURSOR (CONJ h k))))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  MP_TAC(SPECL ([`pc+18763`;`ht_td_sp watch (word_sub stack (word 24))`;`ht_td_ra watch pc`] @
     ht_td_parts [4] @ [`rs:(int64#num)list`;`q:int64`;`prior:num->type->bool`;`old:num->term->bool`;
      `tys:type list`;`tms:term list`;`req:ht_request`;`ds:ht_entry list`;`(ht_task_policy job)`;
      `db:(term list#term)list`;`cells:int64`;`ends:int64`;`used:num`;`room:num`;`limit:num`;
      `classes:int64`;`word_add u (word 1):int64`;`xs:byte list`;`labels:(num list)list`]) HT_TG_T_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_LAW_ROOM THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`ind:int64`;`opbase:int64`;`bijbase:int64`;
       `size:num`;`ds:ht_entry list`;`p:int64`;`q:int64`;`input:byte list`;`c:byte`;`more:byte list`] THEN
    ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[ht_bp_state];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_tg_t_effect] THEN
  DISCH_THEN(fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = ht_td_law_w in
  SUBGOAL_THEN (list_mk_comb(`ht_protected`,[w;`s:x86state`;`t:x86state`])) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_td_law_writes;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  MP_TAC(SPECL (ht_td_back_args w) HT_TD_RECEIPT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC(SPECL ht_td_singleton_args HT_TD_SINGLETON) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `tm:term` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (SPECL ([`pc:num`;ht_td_ret;ht_at_ctx;`u:int64`;`c:byte`;`xs:byte list`;
     `more:byte list`;`watch:bool`;`s:x86state`;`ds:ht_entry list`;`req:ht_request`;`tm:term`])
       HT_TD_LAW_FACT) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS(GEN_REWRITE_RULE I [ht_td_receipt] h))) THEN
    MATCH_MP_TAC(SPECL (ht_td_args @ [`u:int64`;`input:byte list`] @ striplist dest_pair ht_td_st @
      [`s:x86state`;`t:x86state`;w;ht_td_next_ptr;`more:byte list`;`used:num`;`tm:term`])
      HT_TD_PUBLISH) THEN ASM_REWRITE_TAC[]]);;
