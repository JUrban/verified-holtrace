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

