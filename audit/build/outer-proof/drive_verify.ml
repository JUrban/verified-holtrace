(* The driver cannot accept until the handler has checked the exact goal.
   The dispatch contract is a logical premise of this composition theorem. *)
needs "../outer-proof/drive_loop.ml";;

let HT_DRIVE_HEADER = prove
 (`!use_sets bs body a pc stack. ht_drive_storage a bs pc stack /\ bs = APPEND ht_magic body
    ==> ht_drive_region (word_add a (word 11):int64) body pc (word_sub stack (word 24)) /\
        ht_policy_stream use_sets bs = ht_policy_drain use_sets body ht_initial`,
  REWRITE_TAC[ht_drive_storage;ht_drive_region;ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[LENGTH_APPEND;HT_HEADER_LENGTH;
     WORD_RULE `word_sub (word_sub s (word 24)) (word 16):int64 = word_sub s (word 40)`] THEN
  REPEAT STRIP_TAC THENL
   [ASM_ARITH_TAC;NONOVERLAPPING_TAC;NONOVERLAPPING_TAC;
    SUBGOAL_THEN `ht_strip ht_magic (APPEND ht_magic body) = SOME body` ASSUME_TAC THENL
     [REWRITE_TAC[HT_STRIP]; ASM_REWRITE_TAC[ht_policy_stream;ht_bind]]]);;

let HT_DRIVE_RETURN = prove
 (`!pc stack ra b x y goal v u.
      ht_drive_result pc (word_sub stack (word 24)) (ht_drive_saved stack ra b x y) goal v u
      ==> eventually x86
        (\s. ht_drive_return stack ra b x y (read RAX s) s /\
             ht_drive_verdict goal v (read RAX s)) u`,
  REWRITE_TAC[ht_drive_result] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`b:int64`;`x:int64`;`y:int64`;
                      `read RAX u`] HT_DRIVE_EXIT) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_MESON_TAC[ht_drive_return]);;

