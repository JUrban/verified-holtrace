(* The descriptor addresses are those read by the three call sites.
   Each word vector must remain readable across the matcher stack. *)
needs "../../proof/outer_install.ml";;

let ht_xa_place = new_definition
 `ht_xa_place stack ctx (axs:num->int64#int16 list) <=>
    ht_xa_safe ctx axs [(ht_oc_area stack,49544)] /\
    (!k. k < 3 ==> LENGTH(SND(axs k)) < 2 EXP 64)`;;

let HT_XA_DESC = prove
 (`!ctx k. word_add ctx (word((56+16*k)+352)):int64 = ht_xa_desc ctx k /\
           word_add ctx (word((56+16*k)+360)):int64 = word_add (ht_xa_desc ctx k) (word 8)`,
  REWRITE_TAC[ht_xa_desc;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let HT_XA_VECTOR = prove
 (`!stack ctx axs s t k.
    ht_xa_place stack ctx axs /\ ht_xa_views ctx axs s /\
    ht_protected [(ht_oc_area stack,49544)] s t /\ k < 3 ==>
    nonoverlapping (ht_oc_area stack,49544) (ht_xa_desc ctx k,16) /\
    LENGTH(SND(axs k)) < 2 EXP 64 /\
    read (memory :> bytes64 (ht_xa_desc ctx k)) t = FST(axs k) /\
    read (memory :> bytes64 (word_add (ht_xa_desc ctx k) (word 8))) t = word(LENGTH(SND(axs k))) /\
    ht_ex_words (FST(axs k)) (SND(axs k)) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_xa_place] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_xa_views ctx axs t` MP_TAC THENL
   [MATCH_MP_TAC HT_XA_VIEWS_KEEP THEN MAP_EVERY EXISTS_TAC [`[(ht_oc_area stack,49544)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_xa_safe ctx axs [(ht_oc_area stack,49544)]` THEN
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
  let w = `[(ht_oc_area stack,49544)]` and s = `s:x86state` and t = `t:x86state` in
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

let ht_outer_ax_start_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_read_place a bs pc stack layout classes root pins /\
    ht_xa_place (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) axs /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    LENGTH xs < 2 EXP 64 /\ LENGTH more < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH tms) /\
    (read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 ==> pending = NONE) /\
    ?nb tb mb names types nodes.
      ht_xa_set (pc+15185) (pc+6691) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
        nb tb mb axs names types nodes tms s`;;

let HT_OUTER_AX_START = prove
 (ht_outer_ax_start_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_read_place;ht_outer_arrived;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_SPLIT;ht_outer_extra;ht_outer_fixed;ht_outer_position]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_run`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_landing]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  FIRST_ASSUM (fun h ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_STASH h)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_VIEW;ht_outer_base;ht_static] h)) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d ->
    STRIP_ASSUME_TAC (MATCH_MP HT_TERM_COUNT (CONJ p d)))) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun q ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ p q)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC(REWRITE_RULE[ht_sg_equipped]
    (CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE[ht_outer_common] h)))))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_drive_region] (CONJUNCT2(MATCH_MP HT_DRIVE_SMALLER (CONJ h k))))))) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (ARITH_RULE `n < 2 EXP 64 - 1 ==> n < 2 EXP 64`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let args = [`pc:num`;`word_sub (word_sub stack (word 24)) (word 8):int64`;
    mk_var("layout",type_of ht_layout_tm);`root:int64`;el 22 ht_outer_params;`axs:num->int64#int16 list`;
    `tys:type list`;`tms:term list`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `s:x86state`] in
  let cmp = SPECL args HT_OUTER_PATTERNS in
  let fields = snd(strip_comb(rand(concl cmp))) in
  MAP_EVERY EXISTS_TAC (map (fun i -> el i fields) [4;5;6;8;9;10]) THEN
  MP_TAC cmp THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `pc + 6622 = (pc + 568) + 6054`]);;
