(* Entry to return, including both paths for new definitions.
   The axiom-free specialization disables all statement patterns. *)
needs "../../proof/outer_axiom.ml";;
needs "../../proof/flex_entry.ml";;

let ht_outer_rules_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc ==>
    ht_outer_def_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal`;;

let HT_OUTER_RULES = prove
 (ht_outer_rules_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_def_cases] THEN STRIP_TAC THEN
  let fields = ht_outer_row @ [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @
     striplist dest_pair ht_outer_st @ [`s:x86state`] in
  MAP_EVERY X_GEN_TAC fields THEN STRIP_TAC THENL
   [MATCH_MP_TAC(SPECL (ht_outer_args @ fields) HT_OUTER_DEFINE);
    MATCH_MP_TAC(SPECL (ht_outer_args @ fields) HT_OUTER_CLAIM)] THEN ASM_REWRITE_TAC[]);;

let ht_ax_layout = new_definition
 `ht_ax_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc <=>
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_xa_place (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) axs /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_qplace a bs pc layout (word_sub (word_sub stack (word 24)) (word 8)) classes /\
    ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc`;;

let ht_outer_planned_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_ax_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_xa_welltyped axs /\ ht_fp_plan pins whole /\ MAP val ws = ht_expected_term goal ==>
    hoare x86
     (ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_ax_check (ht_xa_allow axs) (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_from (ht_xa_allow axs) env [] goal))`;;

let HT_OUTER_PLANNED = prove
 (ht_outer_planned_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_layout] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL ht_outer_args HT_OUTER_DECLARATIONS) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_outer_xcase] THEN
    (let fields = ht_outer_row @ [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @
       striplist dest_pair ht_outer_st @ [`s:x86state`] in
    MAP_EVERY X_GEN_TAC fields THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPECL (ht_outer_args @ fields) HT_OUTER_X) THEN
    ASM_REWRITE_TAC[ht_outer_common;HT_SG_EQUIPPED]);ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[ht_outer_declarations];
    MATCH_MP_TAC(SPECL ht_outer_args HT_OUTER_RULES)] THEN
  ASM_REWRITE_TAC[ht_outer_common;HT_SG_EQUIPPED]);;

let ht_ax_machine_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_ax_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_xa_welltyped axs /\ ALL ht_fp_side whole /\
    (MAP val ws,MAP ht_pin_text pins) =
      (ht_expected_term goal,MAP ht_fp_row (REVERSE whole)) ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_ax_check (ht_xa_allow axs) (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_from (ht_xa_allow axs) env [] goal))`;;

let HT_AX_MACHINE = prove
 (ht_ax_machine_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun h -> ASSUME_TAC h THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_ax_layout] h)) STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN (fun h -> ASSUME_TAC h THEN
    STRIP_ASSUME_TAC(MATCH_MP HT_FLEX_READY h)) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;ht_t_ctx;`root:int64`;
    el 22 ht_outer_params] HT_MANIFEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_mf_preserved;ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_drive_return];
    MP_TAC(SPECL (map (vsubst [`pc+114`,`pc:num`]) ht_outer_args) HT_OUTER_PLANNED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ht_fp_plan];REWRITE_TAC[hoare]] THEN
    DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state`) THEN
    MATCH_MP_TAC(SPECL (ht_outer_params @ [`s:x86state`;`t:x86state`]) HT_FLEX_PASS) THEN
    ASM_REWRITE_TAC[]]);;

let ht_outer_layout = new_definition
 `ht_outer_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc <=>
    ht_ax_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\ ht_xa_allow axs = (\p. F)`;;

let ht_flex_machine_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL ht_fp_side whole /\
    (MAP val ws,MAP ht_pin_text pins) =
      (ht_expected_term goal,MAP ht_fp_row (REVERSE whole)) ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_opaque_check (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_proves env [] goal))`;;

let HT_FLEX_MACHINE = prove
 (ht_flex_machine_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_layout] THEN STRIP_TAC THEN
  MP_TAC(SPECL ht_outer_args HT_AX_MACHINE) THEN
  ASM_REWRITE_TAC[ht_xa_welltyped;HT_AX_EMPTY;HT_FROM_EMPTY]);;

let ht_outer_machine_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_history whole /\
    (MAP val ws,MAP ht_pin_text pins) =
      (ht_expected_term goal,MAP ht_declaration_pin (REVERSE whole)) ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(whole,[],goal) /\
        ht_history whole /\ ht_proves whole [] goal))`;;

let HT_OUTER_MACHINE = prove
 (ht_outer_machine_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FLEX_EXACT) THEN
  MP_TAC(SPECL (ht_outer_params @ [`MAP ht_fp_exact whole`;`goal:term`]) HT_FLEX_MACHINE) THEN
  ASM_REWRITE_TAC[HT_FP_EXACT;UNWIND_THM1]);;

let HT_MONO_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    (MAP val ws,MAP ht_pin_text pins) = ht_core_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(ht_core_history,[],ht_core_goal) /\
        ht_history ht_core_history /\ ht_proves ht_core_history [] ht_core_goal))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_core_target] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_outer_params @ [`ht_core_history`;`ht_core_goal`]) HT_OUTER_MACHINE) THEN
  ASM_REWRITE_TAC[HT_CORE_HISTORY]);;
