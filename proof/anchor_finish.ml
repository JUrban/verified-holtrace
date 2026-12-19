(* The claim handler has returned one. The final instructions can
   drop a requirement only if the corresponding declaration is already
   in the history. Other checked declarations pass through unchanged. *)
needs "../../proof/typed_requirements.ml";;
needs "../../proof/anchor_compare.ml";;

let ht_anchor_effect = new_definition
 `ht_anchor_effect stack ctx s t <=>
    ht_claim_regs s t /\
    ht_protected [ht_an_scratch stack;(word_add ctx (word 496),16)] s t`;;

let HT_AN_EFFECT = prove
 (`!stack ctx s t u.
    ht_anchor_saved stack s t /\ ht_an_advance_frame ctx t u ==>
    ht_anchor_effect stack ctx s u`,
  REWRITE_TAC[ht_anchor_saved;ht_anchor_effect] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AN_ADVANCE_KEEP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs;ht_protected;ALL]) THEN
  ASM_REWRITE_TAC[ht_claim_regs;ht_protected;ALL] THEN ASM_MESON_TAC[]);;

let ht_anchor_finish_spec =
 `!pc oldpc entry stack ra ctx pin nb tb mb ptr ws names types nodes tms cells ends db used tm ds more.
    SUC used < 2 EXP 64 /\ SUC(LENGTH db) < 2 EXP 64 /\
    ht_indexed ds /\ ht_task_anchors job ds (CONS (MAP val ws) more) /\
    (?d. MEM d ds /\ tm = ht_anchor_fact d) ==>
    ensures x86
     (\s. ht_an_ready pc oldpc entry stack ra ctx pin (LENGTH more) nb tb mb ptr ws names types nodes tms s /\
          read RIP s = word(pc+74) /\ read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          ht_archive cells ends (SUC used) tms (CONS ([],tm) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          (ht_an_cursor ctx pin (SUC(LENGTH more)) s /\ ht_task_anchors job ds (CONS (MAP val ws) more) \/
           ht_an_cursor ctx (word_add pin (word 16)) (LENGTH more) s /\ ht_task_anchors job ds more))
     (ht_anchor_effect stack ctx)`;;

let HT_AN_RESULT = prove
 (`!x ws tm. x = word 0 \/ x = word 1 /\ MAP val (ws:int16 list) = ht_expected_term tm ==>
    ?hit. (x:int64) = (if hit then word 1 else word 0) /\ (hit ==> MAP val ws = ht_expected_term tm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL [EXISTS_TAC `F`;EXISTS_TAC `T`] THEN ASM_REWRITE_TAC[]);;

let HT_ANCHOR_FINISH = prove
 (ht_anchor_finish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`LENGTH(more:(num list)list)`,`n:num`] (SPEC_ALL HT_AN_COMPARE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_AN_RESULT))) ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_anchor_saved]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_claim_regs]) THEN
  FIRST_ASSUM (fun h -> MAP_EVERY ASSUME_TAC (tl(tl(CONJUNCTS(REWRITE_RULE[ht_an_ready]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_an_ready`) h)))))) THEN
  FIRST_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [`LENGTH(more:(num list)list)`,`n:num`] (SPEC_ALL HT_AN_ADVANCE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `hit:bool` THEN FIRST_X_ASSUM (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h])) THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MATCH_MP_TAC HT_TASK_STEP THEN MAP_EVERY EXISTS_TAC [`MAP val (ws:int16 list)`;`tm:term`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:ht_entry` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_AN_EFFECT THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;
