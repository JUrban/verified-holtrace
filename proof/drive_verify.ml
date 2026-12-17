(* The driver cannot accept until the handler has checked the exact goal.
   The dispatch contract is a logical premise of this composition theorem. *)
needs "../../proof/drive_loop.ml";;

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

let ht_drive_verify_spec =
 `!use_sets bs a pc stack ra b x y ctx state_ok goal.
    ht_drive_storage a bs pc stack /\
    ht_drive_contract use_sets pc (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) goal
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y ctx s /\
           (!body u. bs = APPEND ht_magic body /\
                     ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u
                ==> state_ok (word_add a (word 11)) body ht_initial u))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           ht_drive_verdict goal (ht_policy_stream use_sets bs) (read RAX s))`;;

let HT_DRIVE_VERIFY = prove
 (ht_drive_verify_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "region")
    (LABEL_TAC "loop" o MATCH_MP HT_DRIVE_LOOP)) THEN
  REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "region" (fun th ->
    HT_CHAIN_TAC (SPECL [`ra:int64`;`b:int64`;`x:int64`;`y:int64`;`ctx:int64`]
      (MATCH_MP HT_DRIVE_START th))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `body:byte list` (CONJUNCTS_THEN2 (LABEL_TAC "split") ASSUME_TAC)))
      ASSUME_TAC);
    STRIP_TAC THEN MATCH_MP_TAC HT_DRIVE_RETURN THEN EXISTS_TAC `pc:num` THEN
    MATCH_MP_TAC HT_DRIVE_ZERO THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "region" (fun r -> USE_THEN "split" (fun h ->
    MP_TAC(MATCH_MP (SPEC `use_sets:bool` HT_DRIVE_HEADER) (CONJ r h)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  USE_THEN "loop" (fun th ->
    MP_TAC(SPECL [`body:byte list`;`word_add a (word 11):int64`;`ht_initial`;`u:x86state`] th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_POLICY_START];ALL_TAC] THEN
  SPEC_TAC (`u:x86state`,`u:x86state`) THEN
  GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_DRIVE_RETURN THEN
  EXISTS_TAC `pc:num` THEN ASM_REWRITE_TAC[]);;

let HT_DRIVE_SOUND_BY_POLICY = prove
 (`!use_sets bs a pc stack ra b x y ctx state_ok h p.
    ht_drive_storage a bs pc stack /\
    ht_drive_contract use_sets pc (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) (h,p)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y ctx s /\
           (!body u. bs = APPEND ht_magic body /\
                     ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u
                ==> state_ok (word_add a (word 11)) body ht_initial u))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_policy_check use_sets (MAP val bs) = SOME(h,p) /\ ht_policy_derives use_sets h p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_DRIVE_VERIFY) THEN
  REWRITE_TAC[hoare;ht_drive_verdict;GSYM HT_POLICY_STREAM] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MATCH_MP_TAC MONO_IMP THEN
  REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN MESON_TAC[HT_POLICY_SOUND]);;

let HT_DRIVE_SOUND =
  REWRITE_RULE[ht_policy_check;ht_policy_derives] (SPEC `F` HT_DRIVE_SOUND_BY_POLICY);;
let HT_DRIVE_SET_SOUND =
  REWRITE_RULE[ht_policy_check;ht_policy_derives] (SPEC `T` HT_DRIVE_SOUND_BY_POLICY);;
