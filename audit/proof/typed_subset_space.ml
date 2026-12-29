(* The layout for A uses the whole input, initial manifest and oldest
   live memory bounds. No constraints on the contents of future records. *)
needs "../../proof/typed_type_slot.ml";;
needs "../../proof/typed_a.ml";;

let ht_td_a_writes = new_definition
 `ht_td_a_writes stack layout p q =
    let sp = word_sub (word_sub stack (word 24)) (word 8) in
    APPEND (ht_tg_open_writes T sp (FST layout)) (ht_tg_a_writes layout sp p q)`;;

let ht_td_a_space = new_definition
 `ht_td_a_space job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    !p q n. word_add (word_add p (word 32)) (word(32*n)) = opbase /\
       word_add (word_add q (word 64)) (word(64*n)) = bijbase /\ SUC n <= size ==>
    let ctx = FST layout in
    let writes = ht_td_a_writes stack layout p q in
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_exit_clear a bs pc stack writes /\
    ht_td_fixed_clear pc ctx root pins axs vr vectors writes /\
    ALL (nonoverlapping (word_add ctx (word 496),16)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    (?region:num->int64#num. ?names live scratch.
      ht_tg_a_site region names live scratch (pc+18763) (word_sub (word_sub stack (word 24)) (word 8))
         a bs classes ctx layout cells ends room limit (ht_task_policy job) [] ([]:type list) ([]:term list) [] root pins
         (ht_td_span a bs ind (word_add p (word 32)) (word_add q (word 64)) n) p q size)`;;

let ht_td_promote_spec =
 `!region:num->int64#num. !names live scratch pc stack a bs tbl ctx layout cells ends room limit
      ds tys tms db root pins ind opbase bijbase size p q pin rows rs u input c xs more.
    ht_tg_a_site region names live scratch pc stack a bs tbl ctx layout cells ends room limit
      (ht_task_policy job) [] ([]:type list) ([]:term list) [] root pins
      (ht_td_span a bs ind (word_add p (word 32)) (word_add q (word 64)) (LENGTH(FILTER ht_subset_entry ds)))
      p q size /\
    ht_td_ranges a bs ind opbase bijbase size ds (word_add p (word 32)) (word_add q (word 64)) rs /\
    ht_td_manifest root pins ds pin rows /\
    ALL ht_td_empty_row pins /\ ht_full_db (ht_task_policy job) ds db /\
    LENGTH(tys:type list) < 2 EXP 64 /\ LENGTH(tms:term list) < 2 EXP 64 /\
    LENGTH db < 2 EXP 64 /\ ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    LENGTH xs < 2 EXP 64 - 1 ==>
    ht_tg_a_site region names live scratch pc stack (word_add u (word 1)) xs tbl ctx layout
      cells ends room limit (ht_task_policy job) ds tys tms db pin rows rs p q size`;;

let ht_td_promote_defs =
 [ht_tg_a_site;ht_tg_a_clear;ht_tg_start_room;ht_al_site;ht_al_guard;ht_aj_gate;ht_aj_site;
  ht_aj_room;ht_ai_room;ht_ck_clear;ht_al_tail_room;ht_al_room;ht_al_clear;ALL;ALLPAIRS];;

let HT_TD_PROMOTE = prove
 (ht_td_promote_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC ht_td_promote_defs THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_RANGES_BOUNDS) THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o REWRITE_RULE[ht_td_ranges;LET_DEF;LET_END_DEF] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_td_ranges`)) THEN
  MP_TAC(INST [mk_var("rows",type_of ht_nm_pins),mk_var("rest",type_of ht_nm_pins)] (SPEC_ALL HT_TD_PIN_COUNT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(xs:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN (mk_eq(`ctx:int64`,ht_at_ctx)) SUBST_ALL_TAC THEN
  REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH(ht_operators []) < size` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(ht_operators ds) < size` THEN REWRITE_TAC[HT_OI_COUNT;FILTER;LENGTH] THEN
      ARITH_TAC;ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_al_put;ht_aw_clear] o
      (fun h -> MATCH_MP h (ASSUME `LENGTH(ht_operators []) < size`)) o check (is_imp o concl)) THEN
    REWRITE_TAC[ht_al_put;ht_aw_clear] THEN REPEAT CONJ_TAC) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC HT_TD_ARGS_CLEAR ORELSE MATCH_MP_TAC HT_TD_ARGS_WORD) THEN
          MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`];
         MATCH_MP_TAC HT_TD_PIN_CLEAR THEN
          MAP_EVERY EXISTS_TAC [`root:int64`;ht_nm_pins;`ds:ht_entry list`];
         FIRST_ASSUM (MATCH_MP_TAC o check (is_forall o concl))] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let HT_TD_COUNTS = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input tys tms db labels pending s.
    ht_place layout pc (word_sub stack (word 24)) classes /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,pending) s ==>
    LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\ LENGTH db < 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 104))) s = word(LENGTH tys) /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH tms) /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word(LENGTH db) /\
    ht_proof_store (FST layout) cells ends room limit tms db s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TERM_COUNT (CONJ h k)) THEN
    STRIP_ASSUME_TAC(MATCH_MP HT_I_TYPE_COUNT (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (GEN_REWRITE_RULE I [ht_stash] h))) THEN
  ASM_REWRITE_TAC[]);;

let HT_TD_REPLACEABLE = prove
 (`!policy ds tys tms db labels req k xs st.
    ht_full_record policy (CONS k xs) (ds,tys,tms,db,labels,req) = SOME st /\
    ht_kind (CONS k xs) = 0 ==> ht_td_pending req = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_full_replaceable req` MP_TAC THENL
   [ASM_CASES_TAC `ht_full_replaceable req` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_full_record] o
      check (fun h -> is_eq(concl h) && fst(strip_comb(lhs(concl h))) = `ht_full_record`)) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL;ARITH_EQ;option_DISTINCT];ALL_TAC] THEN
  SPEC_TAC (`req:ht_request`,`req:ht_request`) THEN MATCH_MP_TAC ht_request_INDUCT THEN
  REWRITE_TAC[ht_full_replaceable;ht_td_pending]);;
