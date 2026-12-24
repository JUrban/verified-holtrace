(* The statement depends only on retained equations. Auxiliary rows
   supply names in trace order, with no premise on the auxiliary bodies. *)
needs "../../proof/outer_basis.ml";;
needs "../../proof/flex_slice.ml";;

let ht_flex_semantic_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ht_history (ht_fp_extract whole) /\ ht_in_scope (ht_fp_extract whole) goal /\
    (MAP val ws,MAP ht_pin_text pins) =
      (ht_expected_term goal,MAP ht_fp_row (REVERSE whole)) ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_opaque_check (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_proves env [] goal /\
        ([] |- ht_delta (ht_interpret (ht_fp_extract whole)) goal) /\
        ([] |= ht_delta (ht_interpret (ht_fp_extract whole)) goal)))`;;

let HT_FLEX_SEMANTIC = prove
 (ht_flex_semantic_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPECL ht_outer_args HT_FLEX_MACHINE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_FP_SIDE];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `env:(string#term)list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_FP_SEMANTIC THEN
  MAP_EVERY EXISTS_TAC [`env:(string#term)list`;`MAP val (bs:byte list)`] THEN ASM_REWRITE_TAC[]);;

let ht_basis_plan = new_definition
 `ht_basis_plan extra = APPEND (MAP (\name. name,NONE) (REVERSE extra))
                               (MAP ht_fp_exact ht_mono_basis)`;;

let ht_basis_target = new_definition
 `ht_basis_target =
   (ht_expected_term ht_core_goal,MAP ht_declaration_pin (REVERSE ht_mono_basis))`;;

let HT_BASIS_TARGET =
  let th = REWRITE_CONV [ht_basis_target;ht_mono_basis;REVERSE;APPEND;MAP;ht_declaration_pin]
                         `ht_basis_target` in
  TRANS th (ht_core_compute (rand(concl th)));;

let () =
  let first,_ = chop_list 16 (String.split_on_char '\n' ht_core_text) in
  if String.concat "\n" first ^ "\n" <> ht_pinned_text HT_BASIS_TARGET then
    failwith "incorrect five-equation basis or statement";;

let HT_BASIS_PLAN = prove
 (`!extra. ht_fp_extract (ht_basis_plan extra) = ht_mono_basis /\
    MAP ht_fp_row (REVERSE (ht_basis_plan extra)) =
      APPEND (SND ht_basis_target) (MAP (\name. ht_text name,[],[]) extra)`,
  REWRITE_TAC[ht_basis_plan;HT_FP_AUXILIARY;HT_FP_EXTRACT;REVERSE_APPEND;MAP_APPEND;
    ht_basis_target;CONJUNCT2 (MATCH_MP HT_FLEX_EXACT (CONJUNCT1 HT_MONO_BASIS))] THEN
  REWRITE_TAC[MAP_REVERSE;REVERSE_REVERSE;GSYM MAP_o;o_DEF;ht_fp_row;ht_fp_format]);;

let HT_BASIS_SEMANTIC = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc extra.
    ht_outer_layout a bs (pc+114) stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    MAP val ws = FST ht_basis_target /\
    MAP ht_pin_text pins = APPEND (SND ht_basis_target) (MAP (\name. ht_text name,[],[]) extra) ==>
    hoare x86
     (ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits (ht_basis_plan extra) env /\
        ht_opaque_check (MAP val bs) = SOME(env,[],ht_core_goal) /\
        ht_history env /\ ht_proves env [] ht_core_goal /\
        ([] |- ht_delta (ht_interpret ht_mono_basis) ht_core_goal) /\
        ([] |= ht_delta (ht_interpret ht_mono_basis) ht_core_goal)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL (ht_outer_params @ [`ht_basis_plan extra`;`ht_core_goal`]) HT_FLEX_SEMANTIC) THEN
  ASM_REWRITE_TAC[HT_BASIS_PLAN;HT_MONO_BASIS;ht_basis_target]);;
