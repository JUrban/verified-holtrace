(* The generic roots in the scan are absolute claim-cell addresses.
   Each ID reached through the slot cache must denote the projection
   of the actual named term at that position. *)
needs "../outer-proof/sclaim_step.ml";;
needs "../outer-proof/soperand.ml";;

let ht_sl_codes = new_definition
 `ht_sl_codes named nodes f <=>
    !i t. (named:num->term->bool) i t ==>
      (nodes:num->ht_local->bool) (val ((f:ht_local->int64) (ht_localize t []))) (ht_localize t [])`;;

let ht_sl_codes_spec =
 `!named names types nodes ts ks cache wire p cap base tbl masks s f g.
    ht_project_live p cap base tbl masks cache wire named types ts nodes ks (LENGTH ts) s /\
    ht_dag names types named ts /\ cap < 2 EXP 31 /\
    ht_encoded named cache (read memory s) f g ==> ht_sl_codes named nodes f`;;

let HT_SL_CODES = prove
 (ht_sl_codes_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sl_codes;ht_encoded] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL [`i:num`;`t:term`] th)) THEN
  REWRITE_TAC[ASSUME `(named:num->term->bool) i t`] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(SPECL [`named:num->term->bool`;`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ts:int64 list`;`ks:int64 list`;`cache:int64`;`wire:int64`;
      `p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`s:x86state`;`i:num`;`t:term`]
        HT_SB_CACHE) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let HT_SL_LIST = prove
 (`!h slots cache nodes s f a x.
     ht_weave_list slots cache (read memory s) (MAP f h) a x /\
     ALL (\l. nodes (val(f l)) l) h ==>
       ht_cv_list (\b l. ht_sc_root slots cache nodes b l s) a x h`,
  REWRITE_TAC[ht_sc_root] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;ht_weave_list;ht_cv_list;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:ht_local->int64` THEN ASM_REWRITE_TAC[]);;

let HT_SL_REF = prove
 (`!types nodes t w ln f. ht_sl_codes nodes ln f /\ ht_reference types nodes t w ==>
     ln (val(f (ht_localize t []))) (ht_localize t [])`,
  REWRITE_TAC[ht_sl_codes;ht_reference] THEN MESON_TAC[]);;

let ht_sl_archive_spec =
 `!cells ends used tms db s slots types nodes ws i h p nb tb mb names cache f g ln.
    ht_archive cells ends used tms db s /\ used <= 2 EXP 61 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s /\ ht_slot db i (h,p) /\
    ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g /\
    ht_sl_codes nodes ln f ==>
    ?u v. ht_range cells ends slots cache tb types nodes (read memory s) f g i h p u v /\
          ht_cv_list (\b l. ht_sc_root slots cache ln b l s)
                     (ht_cell cells u) (ht_cell cells v) (ht_local_list h) /\
          ht_sc_root slots cache ln (ht_cell cells v) (ht_localize p []) s`;;

let HT_SL_ARCHIVE = prove
 (ht_sl_archive_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (fun th ->
    ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_range;ht_hcodes] th)))) THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`v:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_SL_LIST THEN EXISTS_TAC `f:ht_local->int64` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL HT_ARCHIVE_LOOKUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `start:num` (LABEL_TAC "lookup" o last o CONJUNCTS)) THEN
    REWRITE_TAC[ht_local_list;ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "lookup" (fun th -> ACCEPT_TAC(MATCH_MP HT_SL_REF
      (CONJ (ASSUME `ht_sl_codes nodes ln f`)
        (MATCH_MP (SPEC `j:num` th) (ASSUME `j < LENGTH(h:term list)`)))));
    ASM_REWRITE_TAC[ht_sc_root] THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP HT_SL_REF
      (CONJ (ASSUME `ht_sl_codes nodes ln f`) th)))]);;
