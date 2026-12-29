(* The abstract handler has two obligations, an advancing call and an
   exact final target check. All control between its calls is in ht_drive_mc. *)
needs "../outer-proof/drive.ml";;
needs "../../proof/policy.ml";;

let HT_HOARE_THEN = prove
 (`!pre post. hoare x86 pre post ==>
    !goal s. pre s /\ (!t. post t ==> eventually x86 goal t)
             ==> eventually x86 goal s`,
  REWRITE_TAC[hoare] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM EVENTUALLY_IMP_EVENTUALLY] THEN ASM_MESON_TAC[]);;

let HT_ENSURES_THEN = prove
 (`!pre post frame. ensures x86 pre post frame ==>
    !goal s. pre s /\ (!t. post t /\ frame s t ==> eventually x86 goal t)
             ==> eventually x86 goal s`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM (BETA_RULE (ISPECL [`x86`;`\t:x86state. (post t /\ frame s t)`;
                              `goal:x86state->bool`] EVENTUALLY_IMP_EVENTUALLY))] THEN
  ASM_MESON_TAC[]);;

let HT_DRIVE_SMALLER = prove
 (`!bs c xs rest (a:int64) pc stack. ht_drive_region a bs pc stack /\
         ht_take_record bs = SOME(c,xs,rest)
     ==> LENGTH rest < LENGTH bs /\
         ht_drive_region (word_add a (word(2 + LENGTH xs))) rest pc stack`,
  REWRITE_TAC[ht_drive_region;ALL;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `LENGTH(bs:byte list) < 2 EXP 64` THEN
  UNDISCH_TAC `nonoverlapping (word_sub (stack:int64) (word 16),16) (a,LENGTH(bs:byte list))` THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND] THEN REPEAT STRIP_TAC THEN
  (ASM_ARITH_TAC ORELSE NONOVERLAPPING_TAC));;

let ht_drive_verdict = new_definition
 `ht_drive_verdict goal v (r:int64) <=>
     r = word 0 \/ r = word 1 /\ v = SOME (goal:term list#term)`;;

let ht_drive_contract = new_definition
 `ht_drive_contract use_sets pc stack ctx state_ok keep goal <=>
    (!s a bs st. state_ok a bs st s ==> keep s) /\
    (!s t. ht_drive_frame stack s t ==>
           (keep s ==> keep t) /\ (!a bs st. state_ok a bs st s ==> state_ok a bs st t)) /\
    (!st a. ht_policy_live use_sets st /\ ht_drive_region a [] pc stack ==>
      hoare x86
       (\s. ht_drive_call a [] 0 pc stack ctx 77 s /\ state_ok a [] st s)
       (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
            read RSP s = stack /\ keep s /\
            ht_drive_verdict goal (ht_finish_state st) (read RAX s))) /\
    (!st bs a c xs rest.
      ht_policy_live use_sets st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_drive_route a pc stack ctx (SOME(c,xs,rest)) s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_policy_advance use_sets (CONS (val c) (MAP val xs)) st = SOME st' /\
                   state_ok (word_add a (word(2 + LENGTH xs))) rest st' s)))`;;

let ht_export_contract = new_definition
 `ht_export_contract use_sets pc stack ctx state_ok keep goal <=>
    (!s a bs st. state_ok a bs st s ==> keep s) /\
    (!s t. ht_drive_frame stack s t ==>
           (keep s ==> keep t) /\ (!a bs st. state_ok a bs st s ==> state_ok a bs st t)) /\
    (!st a. ht_policy_live use_sets st /\ ht_drive_region a [] pc stack ==>
      hoare x86
       (\s. ht_drive_call a [] 0 pc stack ctx 77 s /\ state_ok a [] st s)
       (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
            read RSP s = stack /\ keep s /\
            ht_drive_verdict goal (ht_finish_state st) (read RAX s))) /\
    (!st bs a c xs rest.
      ht_policy_live use_sets st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_export_route a pc stack ctx (SOME(c,xs,rest)) s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_policy_advance use_sets (CONS (val c) (MAP val xs)) st = SOME st' /\
                   state_ok (word_add a (word(2 + LENGTH xs))) rest st' s)))`;;

let ht_drive_result = new_definition
 `ht_drive_result pc stack keep goal v s <=>
    ht_drive_out pc stack (read RAX s) s /\ keep s /\ ht_drive_verdict goal v (read RAX s)`;;

let HT_DRIVE_ZERO = prove
 (`!pc stack keep goal v s. ht_drive_out pc stack (word 0) s /\ keep s
    ==> ht_drive_result pc stack keep goal v s`,
  REWRITE_TAC[ht_drive_result;ht_drive_out;ht_drive_verdict] THEN SIMP_TAC[]);;

let HT_CHAIN_TAC th =
  MATCH_MP_TAC(BETA_RULE(MATCH_MP HT_ENSURES_THEN th)) THEN CONJ_TAC;;

let HT_CALL_TAC th =
  MATCH_MP_TAC(BETA_RULE(MATCH_MP HT_HOARE_THEN th)) THEN CONJ_TAC;;

let HT_CONTRACT_TAC =
  REWRITE_TAC[ht_export_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep")
    (CONJUNCTS_THEN2 (LABEL_TAC "frame")
       (CONJUNCTS_THEN2 (LABEL_TAC "eof") (LABEL_TAC "next"))));;

