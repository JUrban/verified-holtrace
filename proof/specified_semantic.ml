(* Success proves the caller's exact target in Model. *)
needs "../../proof/specified_code.ml";;
needs "../../proof/machine_model.ml";;

let HT_SPECIFIED_MACHINE = prove
 (`!bs a pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws goal.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    MAP val ws = ht_expected_term goal ==>
    hoare x86
      (ht_sg_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ([],goal) /\
            ht_derives [] goal /\ ([] |= goal)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC (SPEC_ALL HT_SPECIFIED_CODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_DERIVES_SEMANTIC]);;
