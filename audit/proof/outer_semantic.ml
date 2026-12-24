(* Transfer the call result to the original pure Model calculus.
   Neither a definition theorem nor a library proof is an axiom here. *)
needs "../../proof/prex.ml";;
needs "../../proof/machine_model.ml";;
needs "../../proof/expansion_sound.ml";;

let ht_outer_semantic_spec =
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
        ht_history whole /\ ht_proves whole [] goal /\
        ([] |- ht_delta (ht_interpret whole) goal) /\
        ([] |= ht_delta (ht_interpret whole) goal)))`;;

let HT_OUTER_SEMANTIC = prove
 (ht_outer_semantic_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPECL (ht_outer_params @ [`whole:(string#term)list`;`goal:term`]) HT_OUTER_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_CONSERVATIVE]);;

let HT_MONO_SEMANTIC = prove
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
        ht_history ht_core_history /\ ht_proves ht_core_history [] ht_core_goal /\
        ([] |- ht_delta (ht_interpret ht_core_history) ht_core_goal) /\
        ([] |= ht_delta (ht_interpret ht_core_history) ht_core_goal)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_core_target] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_outer_params @ [`ht_core_history`;`ht_core_goal`]) HT_OUTER_SEMANTIC) THEN
  ASM_REWRITE_TAC[HT_CORE_HISTORY]);;

let HT_PREX_SEMANTIC = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    (MAP val ws,MAP ht_pin_text pins) = ht_prex_target ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ht_opaque_check (MAP val bs) = SOME(ht_prex_history,[],ht_prex_goal) /\
        ht_history ht_prex_history /\ ht_proves ht_prex_history [] ht_prex_goal /\
        ([] |- ht_delta (ht_interpret ht_prex_history) ht_prex_goal) /\
        ([] |= ht_delta (ht_interpret ht_prex_history) ht_prex_goal)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_prex_target] THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL (ht_outer_params @ [`ht_prex_history`;`ht_prex_goal`]) HT_OUTER_SEMANTIC) THEN
  ASM_REWRITE_TAC[HT_PREX_HISTORY]);;
