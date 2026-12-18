(* The entire registered code section, with the Model interpretation of
   actual accepted sequents. The caller supplies the input and arenas. *)
needs "../../proof/eight_code.ml";;
needs "../../proof/machine_model.ml";;

let HT_EIGHT_MACHINE = prove
 (`!bs a pc stack ra b x y layout classes cells ends room limit pool.
    ht_extended_program_layout ht_eight_tail a bs pc stack layout classes cells ends room limit pool ==>
    hoare x86
      (ht_extended_program_entry ht_eight_tail a bs pc stack ra b x y layout classes cells ends room limit pool)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent) /\
            (FST ht_beta_sequent |= SND ht_beta_sequent)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC (SPEC_ALL HT_EIGHT_CODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_DERIVES_SEMANTIC]);;
