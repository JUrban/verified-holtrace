(* Entry to return assuming the extension contract for actual record
   and EOF calls. Success includes the complete history of definitions. *)
needs "../../proof/outer_loop.ml";;

let HT_OUTER_HEADER = prove
 (`!allowed bs body a pc stack. ht_drive_storage a bs pc stack /\ bs = APPEND ht_magic body
    ==> ht_drive_region (word_add a (word 11):int64) body pc (word_sub stack (word 24)) /\
        ht_outer_stream allowed bs = ht_outer_drain allowed body ht_opaque_initial`,
  REWRITE_TAC[ht_drive_storage;ht_drive_region;ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[LENGTH_APPEND;HT_HEADER_LENGTH;
     WORD_RULE `word_sub (word_sub s (word 24)) (word 16):int64 = word_sub s (word 40)`] THEN
  REPEAT STRIP_TAC THENL
   [ASM_ARITH_TAC;NONOVERLAPPING_TAC;NONOVERLAPPING_TAC;
    SUBGOAL_THEN `ht_strip ht_magic (APPEND ht_magic body) = SOME body` ASSUME_TAC THENL
     [REWRITE_TAC[HT_STRIP]; ASM_REWRITE_TAC[ht_outer_stream;ht_bind]]]);;

let HT_OUTER_RETURN = prove
 (`!pc stack ra b x y goal v u.
      ht_outer_result pc (word_sub stack (word 24)) (ht_drive_saved stack ra b x y) goal v u
      ==> eventually x86
        (\s. ht_drive_return stack ra b x y (read RAX s) s /\
             ht_outer_verdict goal v (read RAX s)) u`,
  REWRITE_TAC[ht_outer_result] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`b:int64`;`x:int64`;`y:int64`;
                      `read RAX u`] HT_DRIVE_EXIT) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_MESON_TAC[ht_drive_return]);;

let ht_outer_verify_spec =
 `!allowed bs a pc stack ra b x y ctx state_ok goal.
    ht_drive_storage a bs pc stack /\
    ht_outer_contract allowed pc (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) goal
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y ctx s /\
           (!body u. bs = APPEND ht_magic body /\
                     ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u
                ==> state_ok (word_add a (word 11)) body ht_opaque_initial u))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           ht_outer_verdict goal (ht_outer_stream allowed bs) (read RAX s))`;;

let HT_OUTER_VERIFY = prove
 (ht_outer_verify_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "region")
    (LABEL_TAC "loop" o MATCH_MP HT_OUTER_LOOP)) THEN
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
    STRIP_TAC THEN MATCH_MP_TAC HT_OUTER_RETURN THEN EXISTS_TAC `pc:num` THEN
    MATCH_MP_TAC HT_OUTER_ZERO THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "region" (fun r -> USE_THEN "split" (fun h ->
    MP_TAC(MATCH_MP (SPEC `allowed:term->bool` HT_OUTER_HEADER) (CONJ r h)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  USE_THEN "loop" (fun th ->
    MP_TAC(SPECL [`body:byte list`;`word_add a (word 11):int64`;`ht_opaque_initial`;`u:x86state`] th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_AX_INITIAL];ALL_TAC] THEN
  SPEC_TAC (`u:x86state`,`u:x86state`) THEN
  GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_OUTER_RETURN THEN
  EXISTS_TAC `pc:num` THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_SOUND = prove
 (`!allowed bs a pc stack ra b x y ctx state_ok whole h p.
    ht_drive_storage a bs pc stack /\
    ht_outer_contract allowed pc (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) (whole,h,p)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y ctx s /\
           (!body u. bs = APPEND ht_magic body /\
                     ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u
                ==> state_ok (word_add a (word 11)) body ht_opaque_initial u))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
            ht_ax_check allowed (MAP val bs) = SOME(env,h,p) /\
            ht_history env /\ ht_from allowed env h p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_OUTER_VERIFY) THEN
  REWRITE_TAC[hoare;ht_outer_verdict;HT_OUTER_STREAM] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MATCH_MP_TAC MONO_IMP THEN
  REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN MESON_TAC[HT_AX_SOUND]);;
