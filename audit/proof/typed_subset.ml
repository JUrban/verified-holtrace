(* The A record from the gate through return. The possible next entries
   for the operator and its bijections are just below the live arrays. *)
needs "../../proof/typed_subset_update.ml";;

let ht_td_a_dest = [`word_sub p (word 32):int64`;`word_sub q (word 64):int64`];;
let ht_td_a_locs = [`region:num->int64#num`;`names:num list`;`live:num list`;`scratch:num`;
                     `pc+18763`;ht_td_call_sp];;
let ht_td_parts indexes = map (fun i -> el i ht_td_args) indexes;;
let ht_td_a_at = [`classes:int64`;ht_at_ctx] @ ht_td_parts [4;6;7;8;9];;
let ht_td_a_tables = ht_td_parts [27;28;23;24;25;26] @ ht_td_a_dest @
  [`pin:int64`;mk_var("rows",type_of ht_nm_pins);`rs:(int64#num)list`];;
let ht_td_a_rewind = REWRITE_RULE[WORD_RULE `word_add (word_sub x y) y = x`];;

let ht_td_a_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_a_space job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 65 /\
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_A_CASE = prove
 (ht_td_a_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ARITH] o MATCH_MP HT_LATE_SLOW) THEN
  SUBGOAL_THEN `read RIP s = word(pc+18763)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_place]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_COUNTS (CONJ h k)))) THEN
  MP_TAC(SPECL (ht_td_args @ [`u:int64`;`input:byte list`] @ striplist dest_pair ht_td_st @
    [`s:x86state`]) HT_TD_LINK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (EVERY_TCL
    (map X_CHOOSE_THEN (ht_td_dir_args @ ht_td_types_args)) (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)))] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_book] o last o CONJUNCTS o
    GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_td_names] o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_manifest]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_config]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o GEN_REWRITE_RULE I [ht_td_ranges]) THEN
  FIRST_ASSUM (MP_TAC o ht_td_a_rewind o SPECL (ht_td_a_dest @ [`LENGTH(FILTER ht_subset_entry ds)`]) o
    GEN_REWRITE_RULE I [ht_td_a_space]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF])] THEN
  let store = [`ds:ht_entry list`;`tys:type list`;`tms:term list`;`db:(term list#term)list`] in
  MP_TAC(ht_td_a_rewind(SPECL (ht_td_a_locs @ ht_td_parts [0;1] @ ht_td_a_at @
     store @ ht_td_a_tables @ ht_td_row) HT_TD_PROMOTE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  MP_TAC(ISPECL (ht_td_a_locs @ [`word(pc+54):int64`;`word_add u (word 1):int64`;`xs:byte list`] @
    ht_td_a_at @ [`(ht_task_policy job)`] @ store @ ht_td_types_args @ tl(tl ht_td_dir_args) @ ht_td_a_dest @
      [`2`;`size:num`;`labels:(num list)list`;`req:ht_request`]) HT_TG_A_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~watch`;ASSUME `val(c:byte) = 65`;ht_td_sp;ht_td_ra]) THEN
    ASM_REWRITE_TAC[ht_tg_a_pre;WORD_RULE `word_add (word_sub x y) y = x`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_tg_a_post;ht_tg_sub_effect;
    WORD_RULE `word_add (word_sub x y) y = x`] THEN
  DISCH_THEN(fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = list_mk_comb(`ht_td_a_writes`,ht_td_parts [3;4] @ ht_td_a_dest) in
  SUBGOAL_THEN (list_mk_comb(`ht_protected`,[w;`s:x86state`;`t:x86state`])) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_td_a_writes;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  MP_TAC(SPECL (ht_td_back_args w) HT_TD_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT) THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`] o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_returned]) THEN
  MATCH_MP_TAC(ht_td_a_rewind(SPECL (ht_td_args @ ht_td_row @ striplist dest_pair ht_td_st @
    ht_td_a_dest @ tl(tl ht_td_dir_args) @ ht_td_types_args @ [`s:x86state`;`t:x86state`;w])
    HT_TD_A_UPDATE)) THEN ASM_REWRITE_TAC[]);;
