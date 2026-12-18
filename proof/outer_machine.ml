(* Entry to return, including both paths for new definitions.
   The layout contains buffer and capacity conditions only. *)
needs "../../proof/outer_install.ml";;

let ht_outer_rules_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc whole goal /\
    ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc ==>
    ht_outer_def_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal`;;

let HT_OUTER_RULES = prove
 (ht_outer_rules_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_def_cases] THEN STRIP_TAC THEN
  let fields = ht_outer_row @ [`env:(string#term)list`;`rest:(string#term)list`;`fresh:bool`] @
     striplist dest_pair ht_outer_st @ [`s:x86state`] in
  MAP_EVERY X_GEN_TAC fields THEN STRIP_TAC THENL
   [MATCH_MP_TAC(SPECL (ht_outer_args @ fields) HT_OUTER_DEFINE);
    MATCH_MP_TAC(SPECL (ht_outer_args @ fields) HT_OUTER_CLAIM)] THEN ASM_REWRITE_TAC[]);;

let ht_outer_layout = new_definition
 `ht_outer_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc <=>
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_qplace a bs pc layout (word_sub (word_sub stack (word 24)) (word 8)) classes /\
    ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ht_outer_define_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ht_outer_claim_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc`;;

let ht_outer_machine_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc whole goal.
    ht_outer_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    ht_history whole /\
    (MAP val ws,MAP ht_pin_text pins) =
      (ht_expected_term goal,MAP ht_declaration_pin (REVERSE whole)) ==>
    hoare x86
     (ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(whole,[],goal) /\
        ht_history whole /\ ht_proves whole [] goal))`;;

let HT_OUTER_MACHINE = prove
 (ht_outer_machine_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_layout;PAIR_EQ] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL ht_outer_args HT_OUTER_DECLARATIONS) THEN
  CONJ_TAC THENL [REWRITE_TAC[ht_outer_declarations];
    MATCH_MP_TAC(SPECL ht_outer_args HT_OUTER_RULES)] THEN
  ASM_REWRITE_TAC[ht_outer_common;ht_pin_plan;HT_SG_EQUIPPED]);;

let HT_MONO_MACHINE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws symbols nc.
    ht_outer_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc /\
    (MAP val ws,MAP ht_pin_text pins) = ht_core_target ==>
    hoare x86
     (ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(ht_core_history,[],ht_core_goal) /\
        ht_history ht_core_history /\ ht_proves ht_core_history [] ht_core_goal))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_core_target] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_outer_params @ [`ht_core_history`;`ht_core_goal`]) HT_OUTER_MACHINE) THEN
  ASM_REWRITE_TAC[HT_CORE_HISTORY]);;
