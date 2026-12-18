(* The empty case uses the term comparison as a tail call. The other
   paths save one cursor and push a return address before the scan. *)
needs "../../proof/sclaim.ml";;

let ht_sl_env = new_definition
 `ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s <=>
    ht_sc_args ctx base masks named p il s /\
    nonoverlapping (word pc,451) (ht_sc_area stack 49232) /\
    ht_codes nodes /\ ht_codes types /\ LENGTH il < 2 EXP 64 /\
    !t. ht_protected [ht_sc_area stack 49232] s t ==>
      bytes_loaded t (word pc) ht_sclaim_mc /\
      ht_cv_data (pc+76) ctx slots cache base masks nodes named types p il roots t`;;

let ht_sl_env_tm =
 `ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s`;;

let HT_SL_BYTES = prove
 (`!pc stack ctx slots cache base masks nodes named types p il roots s.
    ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s ==>
    bytes_loaded s (word pc) ht_sclaim_mc /\
    nonoverlapping (word pc,451) (word_sub stack (word 16),16)`,
  REWRITE_TAC[ht_sl_env;ht_protected;ht_sc_area] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];NONOVERLAPPING_TAC]);;

let HT_SL_KEEP = prove
 (`!pc stack ctx slots cache base masks nodes named types p il roots s t.
    ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s /\
    ht_sc_post stack 49232 s t ==>
    ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots t`,
  REWRITE_TAC[ht_sl_env] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[HT_SC_ARGS];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_sc_post;ht_protected]) THEN
  REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_SL_RO = prove
 (`!stack s t. ht_sl_ro s t ==> ht_sc_post stack 49232 s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SC_RO THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[ht_sl_ro;ht_sm_args_keep;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SL_PUSH = prove
 (`!stack s t. ht_sl_push stack s t ==> ht_sc_post stack 49232 s t`,
  REWRITE_TAC[ht_sl_push;ht_sl_ro;ht_sc_post;ht_sc_area;ht_sm_args_keep;ht_claim_regs] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THENL
   [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let ht_sl_cover_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots s i.
    ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s /\ i <= 16 ==>
    ht_cv_env (pc+76) (word_sub stack (word i)) ctx slots cache base masks nodes named types p il roots s`;;

let ht_sl_compare_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b l r i s.
    ht_sl_env pc stack ctx slots cache base masks nodes named types p il roots s /\
    roots a l /\ roots b r /\ i <= 16 ==>
    ht_sc_args ctx base masks named p il s /\
    ht_sc_site (pc+120) (word_sub stack (word i)) ctx slots cache base masks nodes named types p il s /\
    (!t. ht_protected [ht_sc_area (word_sub stack (word i)) 49208] s t ==>
       ht_sc_root slots cache nodes a l t /\ ht_sc_root slots cache nodes b r t)`;;

let HT_SL_COVER = prove
 (ht_sl_cover_spec,
  REWRITE_TAC[ht_sl_env;ht_cv_env;ht_cv_place;ht_sc_area;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `t:x86state` th)) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;
    SIMP_TAC[]]);;

let HT_SL_COMPARE = prove
 (ht_sl_compare_spec,
  REWRITE_TAC[ht_sl_env;ht_sc_site;ht_sc_area;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;ALL_TAC;ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `t:x86state` th)) THEN
  (ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[ht_cv_data;ARITH_RULE `(pc+76)+44=pc+120`] THEN ASM_MESON_TAC[]]));;

let HT_SL_NEST = prove
 (`!stack n s t. n <= 49216 /\ ht_sc_post (word_sub stack (word 16)) n s t ==>
    ht_sc_post stack 49232 s t /\
    read (memory :> bytes64 (word_sub stack (word 8))) t =
    read (memory :> bytes64 (word_sub stack (word 8))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_SC_GROW THEN MAP_EVERY EXISTS_TAC [`16`;`n:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `ht_sc_post (word_sub stack (word 16)) n s t` THEN
    REWRITE_TAC[ht_sc_post;ht_sc_area;ht_protected;ALL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`word_sub stack (word 8):int64`;`8`]) THEN
    ANTS_TAC THENL [NONOVERLAPPING_TAC;REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]]);;

let HT_SL_GROW = prove
 (`!stack n s t. n <= 49232 /\ ht_sc_post stack n s t ==> ht_sc_post stack 49232 s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SC_GROW THEN
  MAP_EVERY EXISTS_TAC [`0`;`n:num`] THEN ASM_REWRITE_TAC[WORD_SUB_0;ADD_CLAUSES]);;

let ht_sl_here env post =
  let h = MATCH_MP HT_SL_KEEP (CONJ env post) in
  ASSUME_TAC post THEN ASSUME_TAC h THEN STRIP_ASSUME_TAC(MATCH_MP HT_SL_BYTES h) THEN
  ASSUME_TAC(MATCH_MP HT_SC_RA (CONJ (ARITH_RULE `49232+8 <= 2 EXP 64`) post));;

let ht_sl_next env before frame =
  ht_sl_here env (MATCH_MP HT_SC_JOIN (CONJ before frame));;


