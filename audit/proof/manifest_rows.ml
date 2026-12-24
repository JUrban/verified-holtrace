(* In-memory view restricted to the name fields used by the guard. *)
needs "../../proof/manifest_scan.ml";;

let ht_mf_rows = new_recursive_definition list_RECURSION
 `(ht_mf_rows p [] s <=> T) /\
  (ht_mf_rows p (CONS h t) s <=>
    read (memory :> bytes64 p) s = FST h /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH(SND h)) /\
    LENGTH(SND h) < 2 EXP 64 /\ ht_input s (FST h) (SND h) /\
    ht_mf_rows (word_add p (word 48)) t s)`;;

let HT_MF_ROWS_KEEP = prove
 (`!t s p rows. read memory t = read memory s ==> (ht_mf_rows p rows t <=> ht_mf_rows p rows s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`rows:(int64#byte list)list`,`rows:(int64#byte list)list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_mf_rows;ht_input;READ_COMPONENT_COMPOSE]);;

let HT_MF_ROWS = prove
 (`!pins p s. ht_pins p pins s /\ ALL ht_pin_bounds pins ==> ht_mf_rows p (MAP FST pins) s`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;MAP;ht_mf_rows;ALL;FST;SND] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_pin_fields p ((p1:int64,p2:byte list),(p1':int64,p2':int16 list),(p1'':int64,p2'':int16 list)) s` ASSUME_TAC THENL
   [FIRST_ASSUM (fun th -> MP_TAC(SPEC `0` (REWRITE_RULE[ht_pins] th))) THEN
    REWRITE_TAC[EL;HD;LENGTH;LT_0;ht_pin_at;MULT_CLAUSES;WORD_ADD_0];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_pin_bounds;ht_pin_fields]) THEN
  REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_pins] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> MP_TAC(SPEC `SUC i` (REWRITE_RULE[ht_pins] th))) THEN
  ASM_REWRITE_TAC[EL;TL;LENGTH;LT_SUC;ht_pin_at;
    ARITH_RULE `48*SUC n = 48+48*n`;WORD_ADD;WORD_ADD_ASSOC]);;

let ht_mf_mem = [bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];;

let ht_mf_line_spec =
 `!pc p n a b xs ys.
   SUC n < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 /\ ~(xs = []) ==>
   ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc+66) /\ read R10 s = p /\ read R11 s = word(SUC n) /\
          read RAX s = a /\ read RBP s = word(LENGTH xs) /\ ht_input s a xs /\
          read (memory :> bytes64 p) s = b /\ ht_input s b ys /\
          read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH ys))
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+105) /\ ~(xs = ys))
     ht_mf_inner`;;

let HT_MF_LINE = prove
 (ht_mf_line_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`p:int64`;`n:num`;`LENGTH(xs:byte list)`;`LENGTH(ys:byte list)`;`b:int64`] HT_MF_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ht_mf_preserve o MATCH_MP HT_MF_PAIR_KEEP)) THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_mf_pass THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`LENGTH(xs:byte list)`;`xs:byte list`;`ys:byte list`;`pc:num`;`a:int64`;`b:int64`] HT_MF_DIFFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE(ht_mf_mem @ [ASSUME `LENGTH(ys:byte list) = LENGTH(xs:byte list)`])) THEN
    ASM_REWRITE_TAC (LENGTH_EQ_NIL::ASSUME `LENGTH(ys:byte list) = LENGTH(xs:byte list)`::ht_mf_mem);
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ht_mf_preserve) THEN ht_mf_pass]);;
