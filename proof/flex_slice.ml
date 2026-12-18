(* Erase the auxiliary rows, wherever they occur in the plan.
   The retained definitions must be a history in their own right
   before we can use them to identify an expanded goal. *)
needs "../../proof/flex_plan.ml";;
needs "../../proof/expansion_slice.ml";;

let ht_fp_retain = new_recursive_definition option_RECURSION
 `(ht_fp_retain NONE (name:string) (env:(string#term)list) = env) /\
  (ht_fp_retain (SOME rhs) name env = CONS (name,rhs) env)`;;

let ht_fp_extract = new_recursive_definition list_RECURSION
 `(ht_fp_extract [] = []) /\
  (ht_fp_extract (CONS d rest) = ht_fp_retain (SND d) (FST d) (ht_fp_extract rest))`;;

let HT_FP_EXTRACT = prove
 (`!small. ht_fp_extract (MAP ht_fp_exact small) = small`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ht_fp_extract;ht_fp_retain;ht_fp_exact;PAIR]);;

let HT_FP_AUXILIARY = prove
 (`!extra whole. ht_fp_extract (APPEND (MAP (\name. name,NONE) extra) whole) =
                 ht_fp_extract whole`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;MAP;ht_fp_extract;ht_fp_retain]);;

let HT_FP_INCLUDES = prove
 (`!whole env. ALL2 ht_fp_fits whole env /\ ht_history env ==>
    ht_includes env (ht_fp_extract whole)`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_includes;ht_fp_extract;ht_origin;option_DISTINCT];ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `env:(string#term)list` list_CASES) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL2;ht_history;ht_fp_fits] THEN
  STRIP_TAC THEN FIRST_X_ASSUM (fun h -> FIRST_ASSUM (fun d ->
    FIRST_ASSUM (fun e -> ASSUME_TAC(MATCH_MP h (CONJ d e))))) THEN
  REWRITE_TAC[ht_includes] THEN ASM_REWRITE_TAC[ht_fp_extract;ht_fp_retain] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_includes;ht_intro]) THENL
   [ASM_MESON_TAC[HT_OLD_ORIGIN];
    REWRITE_TAC[ht_origin] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let HT_FP_SEMANTIC = prove
 (`!whole env bs goal. ALL2 ht_fp_fits whole env /\
    ht_history (ht_fp_extract whole) /\ ht_in_scope (ht_fp_extract whole) goal /\
    ht_opaque_check bs = SOME(env,[],goal) ==>
    ([] |- ht_delta (ht_interpret (ht_fp_extract whole)) goal) /\
    ([] |= ht_delta (ht_interpret (ht_fp_extract whole)) goal)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SLICE_CHECK THEN
  MAP_EVERY EXISTS_TAC [`bs:num list`;`env:(string#term)list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FP_INCLUDES THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_OPAQUE_SOUND]);;

let HT_FP_SIDE = prove
 (`!whole. ht_history (ht_fp_extract whole) ==> ALL ht_fp_side whole`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;ht_fp_extract] THEN
  MP_TAC(ISPEC `SND(h:string#term option)` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `rhs:term` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_fp_retain;ht_history;ht_fp_side;option_DISTINCT;option_INJ;
    ht_fp_closed;HT_SEALED_RHS;ht_intro] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;
