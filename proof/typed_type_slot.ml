(* The b handler from the record boundary. Its operator and bijection
   descriptors point into the live parts of the fixed arrays. *)
needs "../../proof/typed_growth.ml";;
needs "../../proof/typed_b.ml";;

let ht_td_b_writes = new_definition
 `ht_td_b_writes stack layout =
    let sp = word_sub (word_sub stack (word 24)) (word 8) in
    APPEND (ht_tg_open_writes F sp (FST layout))
      (ht_b_writes layout (ht_tg_sp F sp) (ht_tg_buf F sp) 16)`;;

let ht_td_b_space = new_definition
 `ht_td_b_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_tg_b_room (pc+18763) (word_sub (word_sub stack (word 24)) (word 8)) layout a bs classes
        (ht_td_arrays a bs ind opbase bijbase size) /\
    ht_td_slot_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors (ht_td_b_writes stack layout)`;;

let HT_TD_ARGS_CLEAR = prove
 (`!a bs u input c xs more writes.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ALL (nonoverlapping (a,LENGTH bs)) writes ==>
    ALL (nonoverlapping (word_add u (word 1),LENGTH xs)) writes`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(input:byte list)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_TAKE_RECORD;HT_TAKE_LINE] o
      check (fun h -> is_eq(concl h) && fst(strip_comb(lhs(concl h))) = `ht_take_record`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC]);;

let HT_TD_ARGS_WORD = prove
 (`!a bs u input c xs more x y.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    nonoverlapping (x,y) (a,LENGTH bs) ==> nonoverlapping (x,y) (word_add u (word 1),LENGTH xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;
    `more:byte list`;`[(x:int64,y:num)]`] HT_TD_ARGS_CLEAR) THEN
  ASM_REWRITE_TAC[ALL] THEN DISCH_THEN MATCH_MP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  ASM_REWRITE_TAC[]);;

let HT_TD_B_ROOM = prove
 (`!pc stack layout a bs tbl ind opbase bijbase size ds p q rs u input c xs more.
    ht_tg_b_room pc stack layout a bs tbl (ht_td_arrays a bs ind opbase bijbase size) /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    LENGTH xs < 2 EXP 64 - 1 ==>
    ht_tg_b_room pc stack layout (word_add u (word 1)) xs tbl rs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tg_b_room;ht_tg_start_room;ht_b_layout;ALL;ALLPAIRS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [(MATCH_MP_TAC HT_TD_ARGS_CLEAR ORELSE MATCH_MP_TAC HT_TD_ARGS_WORD) THEN
          MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`];
         MATCH_MP_TAC HT_TD_SPAN_CLEAR THEN
          MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`ind:int64`;`opbase:int64`;`bijbase:int64`;
            `size:num`;`ds:ht_entry list`;`p:int64`;`q:int64`]] THEN ASM_REWRITE_TAC[]);;

let ht_td_b_case_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_b_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    val c = 98 /\
    ht_td_arrived a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    eventually x86 (ht_td_after pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more (ds,tys,tms,db,labels,req)) s`;;

let HT_TD_B_CASE = prove
 (ht_td_b_case_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_b_space]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_slot_space]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_b_layout] o last o CONJUNCTS o
    GEN_REWRITE_RULE I [ht_tg_b_room]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_full_live]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  MP_TAC(SPECL (ht_td_args @ [`u:int64`;`input:byte list`] @ striplist dest_pair ht_td_st @
    [`s:x86state`]) HT_TD_LINK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (EVERY_TCL
    (map X_CHOOSE_THEN (ht_td_dir_args @ ht_td_types_args)) (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)))] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_RANGES_BOUNDS) THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I [ht_ck_tables] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ht_aw_live]) THEN
  SUBGOAL_THEN `~watch` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_UNWATCHED) h)) THEN
    ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  let layout = mk_var("layout",type_of ht_layout_tm) in
  MP_TAC(SPECL ([`pc+18763`;ht_td_call_sp;`word(pc+54):int64`;layout] @ ht_td_types_args @
    [`tys:type list`;`tms:term list`;`ds:ht_entry list`;`word_add u (word 1):int64`;`xs:byte list`;
     `classes:int64`;`rs:(int64#num)list`;`p:int64`;`2`;`ht_flt_policy`;`db:(term list#term)list`;
     `labels:(num list)list`;`req:ht_request`]) HT_TG_B_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_type_slots] THEN MATCH_MP_TAC HT_TD_B_ROOM THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`ind:int64`;`opbase:int64`;`bijbase:int64`;
       `size:num`;`ds:ht_entry list`;`p:int64`;`q:int64`;`input:byte list`;`c:byte`;`more:byte list`] THEN
    ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~watch`;ASSUME `val(c:byte) = 98`;ht_td_sp;ht_td_ra]) THEN
    ASM_REWRITE_TAC[ht_tg_b_pre;ht_tg_graph];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_tg_sub_effect;
    WORD_RULE `word_add (word_sub x y) y = x`] THEN
  DISCH_THEN(fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  let w = list_mk_comb(`ht_td_b_writes`,[`stack:int64`;layout]) in
  SUBGOAL_THEN (list_mk_comb(`ht_protected`,[w;`s:x86state`;`t:x86state`])) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_td_b_writes;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  MP_TAC(SPECL (ht_td_back_args w) HT_TD_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC(SPECL (ht_td_report_args `more:byte list`) HT_TD_REPORT) THEN
  ASM_REWRITE_TAC[ht_ax_cursor;ht_ax_tail;ARITH] THEN DISCH_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX t = word 0)`;ht_tg_graph] o
    GEN_REWRITE_RULE I [ht_tg_b_result]) THEN
  EXISTS_TAC (vsubst [`CONS (ty:type) tys`,`tys:type list`] ht_td_st) THEN
  ASM_REWRITE_TAC[ht_td_step;HD;ARITH;ht_bind] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_td_returned]) THEN
  MATCH_MP_TAC(SPECL (ht_td_args @ ht_td_row @ ht_td_change_args @
    [w;`CONS (ty:type) tys`;`tms:term list`;`ht_add_graph types (val(read RAX t)) (ty:type)`])
    HT_TD_SLOT) THEN ASM_REWRITE_TAC[ht_td_extend] THEN
  CONJ_TAC THENL [DISJ1_TAC THEN EXISTS_TAC `ty:type` THEN REWRITE_TAC[];
    SIMP_TAC[ht_add_graph]]);;
