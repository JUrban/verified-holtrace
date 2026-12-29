(* The descriptor addresses are those read by the three call sites.
   Each word vector must remain readable across the matcher stack. *)
needs "../../proof/outer_refs.ml";;

let ht_xa_place = new_definition
 `ht_xa_place stack ctx (axs:num->int64#int16 list) <=>
    ht_xa_safe ctx axs [(ht_oc_area stack,3146120)] /\
    (!k. k < 3 ==> LENGTH(SND(axs k)) < 2 EXP 64)`;;

let HT_XA_DESC = prove
 (`!ctx k. word_add ctx (word((56+16*k)+352)):int64 = ht_xa_desc ctx k /\
           word_add ctx (word((56+16*k)+360)):int64 = word_add (ht_xa_desc ctx k) (word 8)`,
  REWRITE_TAC[ht_xa_desc;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let HT_XA_VECTOR = prove
 (`!stack ctx axs s t k.
    ht_xa_place stack ctx axs /\ ht_xa_views ctx axs s /\
    ht_protected [(ht_oc_area stack,3146120)] s t /\ k < 3 ==>
    nonoverlapping (ht_oc_area stack,3146120) (ht_xa_desc ctx k,16) /\
    LENGTH(SND(axs k)) < 2 EXP 64 /\
    read (memory :> bytes64 (ht_xa_desc ctx k)) t = FST(axs k) /\
    read (memory :> bytes64 (word_add (ht_xa_desc ctx k) (word 8))) t = word(LENGTH(SND(axs k))) /\
    ht_ex_words (FST(axs k)) (SND(axs k)) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_xa_place] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_xa_views ctx axs t` MP_TAC THENL
   [MATCH_MP_TAC HT_XA_VIEWS_KEEP THEN MAP_EVERY EXISTS_TAC [`[(ht_oc_area stack,3146120)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_xa_safe ctx axs [(ht_oc_area stack,3146120)]` THEN
  REWRITE_TAC[ht_xa_views;ht_xa_safe;ht_sg_goal;ht_sg_clear;ALL;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;HT_XA_DESC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let ht_outer_patterns_spec =
 `!pc stack layout root pins axs tys tms names types nodes s.
    ht_outer_compare_place pc stack layout root pins /\
    ht_xa_place stack (FST layout) axs /\ ht_xa_views (FST layout) axs s /\
    ht_sg_stores layout tys tms names types nodes s /\ LENGTH tms < 2 EXP 64 /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+6691)) ht_expect_mc ==>
    ht_xa_set (pc+15185) (pc+6691) stack (FST layout)
      (read (memory :> bytes64 (FST layout)) s)
      (read (memory :> bytes64 (word_add (FST layout) (word 32))) s)
      (read (memory :> bytes64 (word_add (FST layout) (word 64))) s)
      axs names types nodes tms s`;;

let HT_OUTER_PATTERNS = prove
 (ht_outer_patterns_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_compare_place;LET_DEF;LET_END_DEF;ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_xa_set;ht_xa_ready;ALL] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  let w = `[(ht_oc_area stack,3146120)]` and s = `s:x86state` and t = `t:x86state` in
  let vector v = SPECL [`stack:int64`;ht_t_ctx;`axs:num->int64#int16 list`;s;v;`k:num`] HT_XA_VECTOR in
  MP_TAC(vector s) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  X_GEN_TAC t THEN DISCH_TAC THEN
  MP_TAC(vector t) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;s;t;`stack:int64`] HT_OUTER_REFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ALL;fst HT_EXPECT_EXEC;fst HT_OG_EXEC;ht_input;GSYM bytes_loaded] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;
