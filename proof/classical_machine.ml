(* The final result is syntactic. In particular it need not assume that
   the finite individual domain in Model satisfies the infinity axiom. *)
needs "../../proof/outer_machine.ml";;
needs "../../proof/classical_goal.ml";;

let ht_xa_vectors = new_definition
 `ht_xa_vectors (axs:num->int64#int16 list) =
    MAP (\k. MAP val (SND(axs k))) [0;1;2]`;;

let HT_XA_CLASSICAL = prove
 (`!axs. ht_xa_vectors axs = APPEND ht_classical_words [[]] ==>
    ht_xa_allow axs = ht_classical`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_xa_vectors;MAP;APPEND;ht_classical_words;CONS_11] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM;ht_classical;ht_xa_allow] THEN
  X_GEN_TAC `p:term` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `~(ht_expected_term p = [])` ASSUME_TAC THENL
     [SPEC_TAC(`p:term`,`p:term`) THEN MATCH_MP_TAC term_INDUCT THEN
      REWRITE_TAC[ht_expected_term;NOT_CONS_NIL];ALL_TAC] THEN
    DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP
       (ARITH_RULE `k < 3 ==> k = 0 \/ k = 1 \/ k = 2`)) THEN ASM_MESON_TAC[HT_EXPECT_INJ];
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL [EXISTS_TAC `0`;EXISTS_TAC `1`] THEN
    ASM_REWRITE_TAC[ARITH]]);;

let HT_XA_TYPED = prove
 (`!axs env. ht_history env /\ (!p. ht_xa_allow axs p ==> ht_foundational env p) ==>
    ht_xa_welltyped axs`,
  REWRITE_TAC[ht_xa_welltyped] THEN MESON_TAC[HT_X_IDENTITY]);;

let ht_foundation_machine_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_ax_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_history (ht_fp_extract whole) /\
    (!p. ht_xa_allow axs p ==> ht_foundational (ht_fp_extract whole) p) /\
    (MAP val ws,MAP ht_pin_text pins) =
      (ht_expected_term goal,MAP ht_fp_row (REVERSE whole)) ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_ax_check (ht_xa_allow axs) (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_includes env (ht_fp_extract whole) /\
        ht_from (ht_xa_allow axs) env [] goal /\ ht_from (ht_foundational env) env [] goal))`;;

let HT_FOUNDATION_MACHINE = prove
 (ht_foundation_machine_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPECL ht_outer_args HT_AX_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HT_FP_SIDE] THEN MATCH_MP_TAC HT_XA_TYPED THEN
    EXISTS_TAC `ht_fp_extract whole` THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CALL_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `env:(string#term)list` THEN
  ASM_SIMP_TAC[HT_FP_INCLUDES] THEN
  MP_TAC(SPECL [`ht_xa_allow axs`;`whole:(string#term option)list`;`MAP val (bs:byte list)`;
     `env:(string#term)list`;`[]:term list`;`goal:term`] HT_AX_POLICY) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let HT_MIDDLE_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_ax_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_xa_vectors axs = APPEND ht_classical_words [[]] /\
    (MAP val ws,MAP ht_pin_text pins) = ht_middle_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits ht_middle_plan env /\
        ht_ax_check ht_classical (MAP val bs) = SOME(env,[],ht_middle_goal) /\
        ht_history env /\ ht_includes env (ht_fp_extract ht_middle_plan) /\
        ht_from ht_classical env [] ht_middle_goal /\ ht_from (ht_foundational env) env [] ht_middle_goal))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_XA_CLASSICAL) THEN
  MP_TAC(SPECL (ht_outer_params @ [`ht_middle_plan`;`ht_middle_goal`]) HT_FOUNDATION_MACHINE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_middle_target]) THEN
  ASM_REWRITE_TAC[HT_MIDDLE_GOAL]);;

let HT_PAIR_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_ax_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_xa_vectors axs = APPEND ht_classical_words [[]] /\
    (MAP val ws,MAP ht_pin_text pins) = ht_pair_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits ht_pair_plan env /\
        ht_ax_check ht_classical (MAP val bs) = SOME(env,[],ht_pair_goal) /\
        ht_history env /\ ht_includes env (ht_fp_extract ht_pair_plan) /\
        ht_from ht_classical env [] ht_pair_goal /\ ht_from (ht_foundational env) env [] ht_pair_goal))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_XA_CLASSICAL) THEN
  MP_TAC(SPECL (ht_outer_params @ [`ht_pair_plan`;`ht_pair_goal`]) HT_FOUNDATION_MACHINE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_pair_target]) THEN
  ASM_REWRITE_TAC[HT_PAIR_GOAL]);;
