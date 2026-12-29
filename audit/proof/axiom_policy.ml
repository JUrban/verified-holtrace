(* The permitted set is checked against an independently supplied
   history. Matching a larger history preserves the dependencies. *)
needs "../../proof/axiom_stream.ml";;
needs "../../proof/foundations.ml";;
needs "../../proof/flex_slice.ml";;

let HT_FROM_FOUNDATIONS = prove
 (`!allowed env h p.
    ht_from allowed env h p /\ (!q. allowed q ==> ht_foundational env q)
    ==> ht_from (ht_foundational env) env h p`,
  MESON_TAC[HT_FROM_MONO]);;

let HT_X_INCLUDES = prove
 (`!small full p. ht_includes full small /\ ht_foundational small p ==>
                 ht_foundational full p`,
  REWRITE_TAC[ht_foundational;ht_includes] THEN MESON_TAC[]);;

let HT_AX_POLICY = prove
 (`!allowed whole bs env h p.
     (!q. allowed q ==> ht_foundational (ht_fp_extract whole) q) /\
     ALL2 ht_fp_fits whole env /\ ht_ax_check allowed bs = SOME(env,h,p) ==>
     ht_history env /\ ht_from (ht_foundational env) env h p /\
     (!q. allowed q ==> ht_foundational env q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AX_SOUND) THEN
  SUBGOAL_THEN `ht_includes env (ht_fp_extract whole)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_FP_INCLUDES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `!q. allowed q ==> ht_foundational env q` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_X_INCLUDES];ASM_MESON_TAC[HT_FROM_FOUNDATIONS]]);;

let ht_classical = new_definition
 `ht_classical p <=> p = ht_eta_prop \/ p = ht_select_prop`;;

let HT_CLASSICAL = prove
 (`!env. ht_includes env ht_mono_basis ==>
          !p. ht_classical p ==> ht_foundational env p`,
  SIMP_TAC[ht_classical;ht_foundational]);;

let HT_CLASSICAL_SOUND = prove
 (`!bs env h p.
    ht_includes env ht_mono_basis /\ ht_ax_check ht_classical bs = SOME(env,h,p) ==>
    ht_history env /\ ht_from ht_classical env h p /\
    ht_from (ht_foundational env) env h p`,
  MESON_TAC[HT_CLASSICAL;HT_AX_SOUND;HT_FROM_FOUNDATIONS]);;
