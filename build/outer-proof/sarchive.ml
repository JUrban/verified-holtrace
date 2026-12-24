(* In a frame that preserves the archive, the absolute boundaries
   select the same intervals in every scratch state. *)
needs "../outer-proof/srule_run.ml";;

let ht_sa_start = new_definition
 `ht_sa_start ends i s = val(ht_boundary ends i s)`;;

let ht_sa_end = new_definition
 `ht_sa_end ends i s = val(ht_boundary ends (SUC i) s) - 1`;;

let ht_sa_key_spec =
 `!cells ends slots cache tb types nodes s f g i h p u v.
    ht_range cells ends slots cache tb types nodes (read memory s) f g i h p u v ==>
    ht_cell cells u = ht_cell cells (ht_sa_start ends i s) /\
    v = ht_sa_end ends i s /\
    ht_range cells ends slots cache tb types nodes (read memory s) f g i h p
             (ht_sa_start ends i s) (ht_sa_end ends i s)`;;

let HT_SA_KEY = prove
 (ht_sa_key_spec,
  REWRITE_TAC[ht_range;ht_cell;ht_sa_start;ht_sa_end;ht_boundary;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(v+1):int64) - 1 = v` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `v < 2 EXP 61 ==> v + 1 < 2 EXP 64`] THEN ARITH_TAC;
    ASM_REWRITE_TAC[WORD_VAL;WORD_RULE `word(8 * val(word u:int64)):int64 = word(8*u)`]]);;

let HT_SA_ALL = prove
 (`!ls a x (ready:x86state->bool) roots.
    (?t. ready t) /\ (!t. ready t ==> ht_cv_list (roots t) a x ls)
    ==> ht_cv_list (\b l. !t. ready t ==> roots t b l) a x ls`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_cv_list] THENL [MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[];ALL_TAC] THEN
  USE_THEN "ih" (fun th -> MATCH_MP_TAC(SPECL [`word_add a (word 8):int64`;`x:int64`;
     `ready:x86state->bool`;`roots:x86state->int64->ht_local->bool`] th)) THEN ASM_MESON_TAC[]);;

let ht_sa_one_spec =
 `!cells ends used tms db s slots types nodes ws i h p nb tb mb names cache f g ln.
    ht_archive cells ends used tms db s /\ used <= 2 EXP 61 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s /\ ht_slot db i (h,p) /\
    ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g /\
    ht_sl_codes nodes ln f ==>
    ht_range cells ends slots cache tb types nodes (read memory s) f g i h p
      (ht_sa_start ends i s) (ht_sa_end ends i s) /\
    ht_cv_list (\b l. ht_sc_root slots cache ln b l s)
      (ht_cell cells (ht_sa_start ends i s)) (ht_cell cells (ht_sa_end ends i s)) (ht_local_list h) /\
    ht_sc_root slots cache ln (ht_cell cells (ht_sa_end ends i s)) (ht_localize p []) s /\
    (ht_flat_type tb slots (ht_cell cells (ht_sa_end ends i s)) (read memory s) = word 0
       ==> ht_wt p /\ typeof p = Bool)`;;

let HT_SA_ONE = prove
 (ht_sa_one_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP (SPEC_ALL HT_SL_ARCHIVE) th) THEN
      STRIP_ASSUME_TAC th) THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP HT_SA_KEY) MP_TAC))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC (el 3 (CONJUNCTS (REWRITE_RULE[ht_range] (check (fun h -> fst(strip_comb(concl h)) = `ht_range`) th))))) THEN
  REWRITE_TAC[ht_flat_type;GSYM READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[HT_GOAL_BOOL_WORD]);;

let ht_sa_db = new_definition
 `ht_sa_db cells ends used tms db slots types nodes ws nb tb mb names cache f g ln s <=>
    ht_archive cells ends used tms db s /\ used <= 2 EXP 61 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s /\
    ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g /\
    ht_sl_codes nodes ln f`;;

let ht_sa_roots = new_definition
 `ht_sa_roots ready slots cache ln b l <=>
    !t. ready t ==> ht_sc_root slots cache ln b l t`;;

let ht_sa_choose_spec =
 `!cells ends used tms db slots types nodes ws nb tb mb names cache f g ln ready i h p u v.
    ht_slot db i (h,p) /\ (?t. ready t) /\
    (!t. ready t ==>
      ht_sa_db cells ends used tms db slots types nodes ws nb tb mb names cache f g ln t /\
      ht_sa_start ends i t = u /\ ht_sa_end ends i t = v)
    ==> ht_cv_list (ht_sa_roots ready slots cache ln)
          (ht_cell cells u) (ht_cell cells v) (ht_local_list h) /\
        ht_sa_roots ready slots cache ln (ht_cell cells v) (ht_localize p []) /\
        (!t. ready t ==>
          ht_range cells ends slots cache tb types nodes (read memory t) f g i h p u v /\
          (ht_flat_type tb slots (ht_cell cells v) (read memory t) = word 0
            ==> ht_wt p /\ typeof p = Bool))`;;

let HT_SA_CHOOSE = prove
 (ht_sa_choose_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "db"))) THEN
  let one =
    X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
    USE_THEN "db" (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_sa_db]
      (MATCH_MP (SPEC `s:x86state` th) (ASSUME `(ready:x86state->bool) s`)))) THEN
    MP_TAC(SPEC_ALL HT_SA_ONE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[] in
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`ht_local_list h`;`ht_cell cells u`;`ht_cell cells v`;`ready:x86state->bool`;
      `\t b l. ht_sc_root slots cache ln b l t`] HT_SA_ALL) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN one;REWRITE_TAC[GSYM ht_sa_roots;ETA_AX]];
    REWRITE_TAC[ht_sa_roots] THEN one;
    one]);;
