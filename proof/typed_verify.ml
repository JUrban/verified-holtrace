(* The remaining premises are the initial state, the two real handler
   calls in ht_td_contract and their frame obligations. *)
needs "../../proof/typed_requirements.ml";;
needs "../../proof/typed_loop.ml";;
needs "../../proof/plain_fermat.ml";;

let HT_TD_INITIAL = prove
 (`!policy. ht_full_live policy ht_full_initial`,
  REWRITE_TAC[ht_full_initial;ht_full_live;ht_theory;ht_full_db;ALL]);;

let HT_TD_HEADER = prove
 (`!policy bs body a pc stack. ht_drive_storage a bs pc stack /\ bs = APPEND ht_magic body
    ==> ht_drive_region (word_add a (word 11):int64) body pc (word_sub stack (word 24)) /\
        ht_full_check policy (MAP val bs) = ht_td_drain policy body ht_full_initial`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP (SPEC `T` HT_DRIVE_HEADER)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_TD_STREAM]);;

let HT_TD_RETURN = prove
 (`!pc stack ra b x y goal v u.
      ht_td_result pc (word_sub stack (word 24)) (ht_drive_saved stack ra b x y) goal v u
      ==> eventually x86
        (\s. ht_drive_return stack ra b x y (read RAX s) s /\
             ht_td_verdict goal v (read RAX s)) u`,
  REWRITE_TAC[ht_td_result] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`b:int64`;`x:int64`;`y:int64`;
                      `read RAX u`] HT_TD_EXIT) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_MESON_TAC[ht_drive_return]);;

let ht_td_verify_spec =
 `!policy bs a pc stack ra b x y ctx state_ok goal.
    ht_drive_storage a bs pc stack /\
    ht_td_contract policy pc (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) goal
    ==> hoare x86
      (\s. ht_td_begin a bs pc stack ra b x y ctx s /\
           (!body u. bs = APPEND ht_magic body /\
                     ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u
                ==> state_ok (word_add a (word 11)) body ht_full_initial u))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           ht_td_verdict goal (ht_full_check policy (MAP val bs)) (read RAX s))`;;

let HT_TD_VERIFY = prove
 (ht_td_verify_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "region")
    (LABEL_TAC "loop" o MATCH_MP HT_TD_LOOP)) THEN
  REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "region" (fun th ->
    HT_CHAIN_TAC (SPECL [`ra:int64`;`b:int64`;`x:int64`;`y:int64`;`ctx:int64`]
      (MATCH_MP HT_TD_START th))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `body:byte list` (CONJUNCTS_THEN2 (LABEL_TAC "split") ASSUME_TAC)))
      ASSUME_TAC);
    STRIP_TAC THEN MATCH_MP_TAC HT_TD_RETURN THEN EXISTS_TAC `pc:num` THEN
    MATCH_MP_TAC HT_TD_ZERO THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "region" (fun r -> USE_THEN "split" (fun h ->
    MP_TAC(MATCH_MP (SPEC `policy:term->bool` HT_TD_HEADER) (CONJ r h)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  USE_THEN "loop" (fun th ->
    MP_TAC(SPECL [`body:byte list`;`word_add a (word 11):int64`;`ht_full_initial`;`u:x86state`] th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_TD_INITIAL];ALL_TAC] THEN
  SPEC_TAC (`u:x86state`,`u:x86state`) THEN
  GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_TD_RETURN THEN
  EXISTS_TAC `pc:num` THEN ASM_REWRITE_TAC[]);;

let ht_td_target = new_definition
 `ht_td_target job (ds,h,p) <=> ht_task_anchors job ds [] /\ h = [] /\ p = (ht_task_goal job)`;;

let HT_TD_ACCEPT = prove
 (`!bs r. ht_td_verdict (ht_td_target job) (ht_full_check (ht_task_policy job) bs) r ==>
    r = word 0 \/ r = word 1 /\
      ?ds. ht_task_check job bs = SOME ds /\ ht_task_result job (MAP ht_translate ds)`,
  REWRITE_TAC[ht_td_verdict;EXISTS_PAIR_THM;ht_td_target] THEN
  MESON_TAC[HT_TASK_DONE;HT_TASK_PLAIN]);;

let HT_TD_TARGET = prove
 (`!bs a pc stack ra b x y ctx state_ok.
    ht_drive_storage a bs pc stack /\
    ht_td_contract (ht_task_policy job) pc (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) (ht_td_target job)
    ==> hoare x86
      (\s. ht_td_begin a bs pc stack ra b x y ctx s /\
           (!body u. bs = APPEND ht_magic body /\
                     ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u
                ==> state_ok (word_add a (word 11)) body ht_full_initial u))
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\
            ?ds. ht_task_check job (MAP val bs) = SOME ds /\ ht_task_result job (MAP ht_translate ds)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_TD_VERIFY) THEN
  REWRITE_TAC[hoare] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MATCH_MP_TAC MONO_IMP THEN
  REWRITE_TAC[] THEN SPEC_TAC(`s:x86state`,`s:x86state`) THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN MESON_TAC[HT_TD_ACCEPT]);;
