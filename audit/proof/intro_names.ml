needs "../../proof/intro_cover.ml";;
needs "../../proof/typed_instance.ml";;

let HT_INTRO_KEY = prove
 (`!n. MAP val (ht_mf_key n) = ht_text n`,
  REWRITE_TAC[ht_mf_key;ht_text] THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[MAP;VAL_WORD;DIMINDEX_8;ARITH;MOD_LT;HT_ASCII_BOUND]);;

let HT_INTRO_NAMES = prove
 (`!plan root pins ds pin rows.
    ht_intro_cover plan (MAP (MAP val) (ht_td_names pins)) /\
    ht_td_manifest root pins ds pin rows ==> ht_intro_basis plan ds`,
  REWRITE_TAC[ht_intro_cover;ht_intro_basis;ht_td_manifest;GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:string` THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `n:string`) THEN REWRITE_TAC[ASSUME `MEM n ht_axiom_names`] THEN
  SUBGOAL_THEN `MEM (ht_mf_key n) (ht_td_names pins)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_td_names;MAP_APPEND;MEM_APPEND] THEN DISJ1_TAC THEN
    FIRST_ASSUM (SUBST1_TAC o REWRITE_RULE[ht_td_names] o check (fun h ->
      is_eq(concl h) && lhs(concl h) = `ht_td_names pre`)) THEN
    REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `n:string` THEN ASM_REWRITE_TAC[HT_CONSUMED_SYMBOL];
    SUBGOAL_THEN `MEM (ht_text n) (MAP (MAP val) (ht_td_names pins))`
      (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `ht_mf_key n` THEN ASM_REWRITE_TAC[HT_INTRO_KEY]]);;

let HT_INTRO_CONFIG = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
    ==> ht_intro_cover (ht_task_plan job) (MAP (MAP val) (ht_td_names pins))`,
  REWRITE_TAC[ht_td_config] THEN SIMP_TAC[]);;
