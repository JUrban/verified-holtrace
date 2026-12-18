(* The handler contract includes the jump at byte 54 and the checks
   before byte 59. Only a checked transition may enter the next record. *)
needs "../../proof/outer_start.ml";;

let ht_outer_contract = new_definition
 `ht_outer_contract allowed pc stack ctx state_ok keep goal <=>
    (!s a bs st. state_ok a bs st s ==> keep s) /\
    (!s t. ht_drive_frame stack s t ==>
           (keep s ==> keep t) /\ (!a bs st. state_ok a bs st s ==> state_ok a bs st t)) /\
    (!st a. ht_ledger allowed st /\ ht_drive_region a [] pc stack ==>
      hoare x86
       (\s. ht_outer_call a [] 0 pc stack ctx 77 s /\ state_ok a [] st s)
       (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
            read RSP s = stack /\ keep s /\
            ht_outer_verdict goal (ht_opaque_finish st) (read RAX s))) /\
    (!st bs a c xs rest.
      ht_ledger allowed st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_outer_route a pc stack ctx (SOME(c,xs,rest)) s /\ state_ok a bs st s)
       (\s. (ht_drive_out pc stack (word 0) s /\ keep s) \/
            (?tail st'. ht_ax_tail (val c) xs rest tail /\
             ht_outer_resume (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail pc stack ctx s /\
             ht_ax_step allowed (CONS (val c) (MAP val xs)) st = SOME st' /\
             state_ok (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail st' s)))`;;

let HT_OUTER_CONTRACT_TAC =
  REWRITE_TAC[ht_outer_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep")
    (CONJUNCTS_THEN2 (LABEL_TAC "frame")
       (CONJUNCTS_THEN2 (LABEL_TAC "eof") (LABEL_TAC "next"))));;

let ht_outer_eof_spec =
 `!allowed pc stack ctx state_ok keep goal.
    ht_outer_contract allowed pc stack ctx state_ok keep goal ==>
    !st a s. ht_ledger allowed st /\ ht_drive_region a [] pc stack /\
             ht_drive_next a [] pc stack ctx s /\ state_ok a [] st s ==>
       eventually x86 (ht_outer_result pc stack keep goal (ht_opaque_finish st)) s`;;

let HT_OUTER_EOF = prove
 (ht_outer_eof_spec,
  REPEAT GEN_TAC THEN HT_OUTER_CONTRACT_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> HT_CHAIN_TAC (SPEC `ctx:int64` (MATCH_MP HT_DRIVE_EOF th))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  USE_THEN "eof" (fun th -> HT_CALL_TAC(MATCH_MP th
    (CONJ (ASSUME `ht_ledger allowed st`) (ASSUME `ht_drive_region (a:int64) [] pc stack`)))) THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "frame" (fun th -> ASM_MESON_TAC[th]);ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`read RAX v`] HT_DRIVE_FINISH) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_outer_result] THEN
  SUBGOAL_THEN `read RAX t = read RAX v` SUBST1_TAC THENL
   [ASM_MESON_TAC[ht_drive_out]; ASM_MESON_TAC[]]);;

let HT_OUTER_SMALLER = prove
 (`!bs c xs more tail a pc stack.
    ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,more) /\
    ht_ax_tail (val c) xs more tail ==>
    LENGTH tail < LENGTH bs /\
    ht_drive_region (ht_ax_cursor (val c) xs (word_add a (word(2 + LENGTH xs)))) tail pc stack`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_tail;ht_ax_cursor] THEN COND_CASES_TAC THEN
  STRIP_TAC THENL
   [FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
       STRIP_ASSUME_TAC(MATCH_MP HT_DRIVE_SMALLER (CONJ h k)))) THEN
    MP_TAC(SPECL [`more:byte list`;`word 116:byte`;`xs:byte list`;`tail:byte list`;
        `word_add a (word(2 + LENGTH(xs:byte list))):int64`;`pc:num`;`stack:int64`] HT_DRIVE_SMALLER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_DRIVE_SMALLER THEN EXISTS_TAC `c:byte` THEN ASM_REWRITE_TAC[]]);;

let HT_OUTER_CARRY = prove
 (`!allowed bs c xs more tail st st' pc stack keep goal s.
    ht_take_record bs = SOME(c,xs,more) /\ ht_ax_tail (val c) xs more tail /\
    ht_ax_step allowed (CONS (val c) (MAP val xs)) st = SOME st' /\
    eventually x86 (ht_outer_result pc stack keep goal (ht_outer_drain allowed tail st')) s
    ==> eventually x86 (ht_outer_result pc stack keep goal (ht_outer_drain allowed bs st)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `eventually x86 (ht_outer_result pc stack keep goal (ht_outer_drain allowed tail st')) s` THEN
  SPEC_TAC(`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  REWRITE_TAC[ht_outer_result;ht_outer_verdict] THEN ASM_MESON_TAC[HT_OUTER_STEP]);;

let ht_outer_loop_spec =
 `!allowed pc stack ctx state_ok keep goal.
    ht_outer_contract allowed pc stack ctx state_ok keep goal ==>
    !bs a st s. ht_ledger allowed st /\ ht_drive_region a bs pc stack /\
                ht_drive_next a bs pc stack ctx s /\ state_ok a bs st s ==>
      eventually x86 (ht_outer_result pc stack keep goal (ht_outer_drain allowed bs st)) s`;;

let HT_OUTER_LOOP = prove
 (ht_outer_loop_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    LABEL_TAC "empty" (MATCH_MP HT_OUTER_EOF th) THEN MP_TAC th) THEN
  HT_OUTER_CONTRACT_TAC THEN GEN_TAC THEN WF_INDUCT_TAC `LENGTH (bs:byte list)` THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "live")
    (CONJUNCTS_THEN2 (LABEL_TAC "space")
      (CONJUNCTS_THEN2 (LABEL_TAC "start") (LABEL_TAC "state")))) THEN
  ASM_CASES_TAC `bs:byte list = []` THENL
   [SUBST_ALL_TAC (ASSUME `bs:byte list = []`) THEN REWRITE_TAC[HT_OUTER_EMPTY] THEN
    USE_THEN "empty" (fun th -> MATCH_MP_TAC(SPECL [`st:(string#term)list#bool#type list#term list#(term list#term)list#(num list)list#ht_rule option`;`a:int64`] th)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "space" (fun th -> HT_CHAIN_TAC(SPEC `ctx:int64`
    (MATCH_MP HT_DRIVE_BODY (CONJ (ASSUME `~(bs:byte list = [])`) th)))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `state_ok (a:int64) (bs:byte list) (st:(string#term)list#bool#type list#term list#(term list#term)list#(num list)list#ht_rule option) (u:x86state):bool` ASSUME_TAC THENL
   [USE_THEN "frame" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ht_drive_frame stack s u`))) THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPEC `ht_take_record bs` (cases "option")) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `xs:byte list`
      (X_CHOOSE_THEN `rest:byte list` (LABEL_TAC "read"))))) THENL
   [MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
    MATCH_MP_TAC HT_OUTER_ZERO THEN CONJ_TAC THENL
     [UNDISCH_TAC `ht_outer_route a pc stack ctx (ht_take_record bs) u` THEN
      ASM_REWRITE_TAC[ht_outer_route];ASM_MESON_TAC[]];ALL_TAC] THEN
  USE_THEN "next" (fun th -> USE_THEN "live" (fun l -> USE_THEN "space" (fun p ->
    USE_THEN "read" (fun h -> HT_CALL_TAC(MATCH_MP th (CONJ l (CONJ p h))))))) THENL
   [UNDISCH_TAC `ht_outer_route a pc stack ctx (ht_take_record bs) u` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(DISJ_CASES_THEN2 MP_TAC MP_TAC) THENL
   [DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
    MATCH_MP_TAC HT_OUTER_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:byte list`
   (X_CHOOSE_THEN `st':(string#term)list#bool#type list#term list#(term list#term)list#(num list)list#ht_rule option`
    (CONJUNCTS_THEN2 (LABEL_TAC "tail") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "advance") (LABEL_TAC "state2")))))) THEN
  let next = `ht_ax_cursor (val (c:byte)) xs (word_add a (word(2 + LENGTH xs)))` in
  HT_CHAIN_TAC(SPECL [next;`tail:byte list`;`pc:num`;`stack:int64`;`ctx:int64`] HT_OUTER_RESUME) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "resume") (LABEL_TAC "preserved")) THEN
  USE_THEN "space" (fun p -> USE_THEN "read" (fun r ->
    USE_THEN "tail" (fun t -> MP_TAC(MATCH_MP HT_OUTER_SMALLER (CONJ p (CONJ r t)))))) THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_OUTER_CARRY THEN
  MAP_EVERY EXISTS_TAC [`c:byte`;`xs:byte list`;`rest:byte list`;`tail:byte list`;`st':(string#term)list#bool#type list#term list#(term list#term)list#(num list)list#ht_rule option`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun th -> MATCH_MP_TAC(MATCH_MP th
    (ASSUME `LENGTH(tail:byte list) < LENGTH(bs:byte list)`))) THEN
  EXISTS_TAC next THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "live" (fun l -> USE_THEN "advance" (fun h ->
      ACCEPT_TAC(MATCH_MP HT_AX_STEP (CONJ l h))));
    USE_THEN "frame" (fun f -> USE_THEN "preserved" (fun h ->
      USE_THEN "state2" (fun i ->
        ACCEPT_TAC(MATCH_MP (CONJUNCT2 (MATCH_MP f h)) i))))]);;
