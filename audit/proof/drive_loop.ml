(* The abstract handler has two obligations, an advancing call and an
   exact final target check. All control between its calls is in ht_drive_mc. *)
needs "../../proof/drive.ml";;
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
  REWRITE_TAC[ht_drive_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep")
    (CONJUNCTS_THEN2 (LABEL_TAC "frame")
       (CONJUNCTS_THEN2 (LABEL_TAC "eof") (LABEL_TAC "next"))));;

let ht_drive_empty_spec =
 `!use_sets pc stack ctx state_ok keep goal.
    ht_drive_contract use_sets pc stack ctx state_ok keep goal ==>
    !st a s. ht_policy_live use_sets st /\ ht_drive_region a [] pc stack /\
             ht_drive_next a [] pc stack ctx s /\ state_ok a [] st s ==>
       eventually x86 (ht_drive_result pc stack keep goal (ht_finish_state st)) s`;;

let HT_DRIVE_EMPTY = prove
 (ht_drive_empty_spec,
  REPEAT GEN_TAC THEN HT_CONTRACT_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> HT_CHAIN_TAC (SPEC `ctx:int64` (MATCH_MP HT_DRIVE_EOF th))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  USE_THEN "eof" (fun th -> HT_CALL_TAC(MATCH_MP th
    (CONJ (ASSUME `ht_policy_live use_sets st`) (ASSUME `ht_drive_region (a:int64) [] pc stack`)))) THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "frame" (fun th -> ASM_MESON_TAC[th]);ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`read RAX v`] HT_DRIVE_FINISH) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_drive_result] THEN
  SUBGOAL_THEN `read RAX t = read RAX v` SUBST1_TAC THENL
   [ASM_MESON_TAC[ht_drive_out]; ASM_MESON_TAC[]]);;

let HT_DRIVE_CARRY = prove
 (`!use_sets bs c xs rest st st' pc stack keep goal s.
    ht_take_record bs = SOME(c,xs,rest) /\
    ht_policy_advance use_sets (CONS (val c) (MAP val xs)) st = SOME st' /\
    eventually x86 (ht_drive_result pc stack keep goal (ht_policy_drain use_sets rest st')) s
    ==> eventually x86 (ht_drive_result pc stack keep goal (ht_policy_drain use_sets bs st)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `eventually x86 (ht_drive_result pc stack keep goal (ht_policy_drain use_sets rest st')) s` THEN
  SPEC_TAC(`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  REWRITE_TAC[ht_drive_result;ht_drive_verdict] THEN ASM_MESON_TAC[HT_POLICY_STEP]);;

let ht_drive_loop_spec =
 `!use_sets pc stack ctx state_ok keep goal.
    ht_drive_contract use_sets pc stack ctx state_ok keep goal ==>
    !bs a st s. ht_policy_live use_sets st /\ ht_drive_region a bs pc stack /\
                ht_drive_next a bs pc stack ctx s /\ state_ok a bs st s ==>
      eventually x86 (ht_drive_result pc stack keep goal (ht_policy_drain use_sets bs st)) s`;;

let HT_DRIVE_LOOP = prove
 (ht_drive_loop_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    LABEL_TAC "empty" (MATCH_MP HT_DRIVE_EMPTY th) THEN MP_TAC th) THEN
  HT_CONTRACT_TAC THEN GEN_TAC THEN WF_INDUCT_TAC `LENGTH (bs:byte list)` THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "live")
    (CONJUNCTS_THEN2 (LABEL_TAC "space")
      (CONJUNCTS_THEN2 (LABEL_TAC "start") (LABEL_TAC "state")))) THEN
  ASM_CASES_TAC `bs:byte list = []` THENL
   [SUBST_ALL_TAC (ASSUME `bs:byte list = []`) THEN REWRITE_TAC[HT_POLICY_EMPTY] THEN
    USE_THEN "empty" (fun th -> MATCH_MP_TAC(SPECL [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;`a:int64`] th)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "space" (fun th -> HT_CHAIN_TAC(SPEC `ctx:int64`
    (MATCH_MP HT_DRIVE_BODY (CONJ (ASSUME `~(bs:byte list = [])`) th)))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `state_ok (a:int64) (bs:byte list) (st:type list#term list#(term list#term)list#(num list)list#ht_rule option) (u:x86state):bool` ASSUME_TAC THENL
   [USE_THEN "frame" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_drive_frame stack s u`))) THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPEC `ht_take_record bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `xs:byte list`
      (X_CHOOSE_THEN `rest:byte list` (LABEL_TAC "read"))))) THENL
   [MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
    MATCH_MP_TAC HT_DRIVE_ZERO THEN CONJ_TAC THENL
     [UNDISCH_TAC `ht_drive_route a pc stack ctx (ht_take_record bs) u` THEN
      ASM_REWRITE_TAC[ht_drive_route];ASM_MESON_TAC[]];ALL_TAC] THEN
  USE_THEN "next" (fun th -> USE_THEN "live" (fun l -> USE_THEN "space" (fun p ->
    USE_THEN "read" (fun h -> HT_CALL_TAC(MATCH_MP th (CONJ l (CONJ p h))))))) THENL
   [UNDISCH_TAC `ht_drive_route a pc stack ctx (ht_take_record bs) u` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "result"))) THEN
  HT_CHAIN_TAC (SPECL [`word_add a (word(2 + LENGTH(xs:byte list))):int64`;
    `rest:byte list`;`pc:num`;`stack:int64`;`ctx:int64`;`read RAX v`] HT_DRIVE_RESUME) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN ASM_CASES_TAC `read RAX v = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
    MATCH_MP_TAC HT_DRIVE_ZERO THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "resume") (LABEL_TAC "preserved")) THEN
  REMOVE_THEN "result" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `st':type list#term list#(term list#term)list#(num list)list#ht_rule option`
   (CONJUNCTS_THEN2 (LABEL_TAC "advance") (LABEL_TAC "state2"))) THEN
  USE_THEN "space" (fun p -> USE_THEN "read" (fun r ->
    MP_TAC(MATCH_MP HT_DRIVE_SMALLER (CONJ p r)))) THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_DRIVE_CARRY THEN
  MAP_EVERY EXISTS_TAC [`c:byte`;`xs:byte list`;`rest:byte list`;`st':type list#term list#(term list#term)list#(num list)list#ht_rule option`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun th -> MATCH_MP_TAC(MATCH_MP th
    (ASSUME `LENGTH(rest:byte list) < LENGTH(bs:byte list)`))) THEN
  EXISTS_TAC `word_add a (word(2 + LENGTH(xs:byte list))):int64` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "live" (fun l -> USE_THEN "advance" (fun h ->
      ACCEPT_TAC(MATCH_MP HT_POLICY_LIVE (CONJ l h))));
    USE_THEN "frame" (fun f -> USE_THEN "preserved" (fun h ->
      USE_THEN "state2" (fun i ->
        ACCEPT_TAC(MATCH_MP (CONJUNCT2 (MATCH_MP f h)) i))))]);;
