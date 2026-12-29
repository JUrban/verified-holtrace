(* The pending opcode must be empty before a target can be tested. *)
needs "../outer-proof/specified_end.ml";;

let ht_sg_claims_spec =
 `!pc stack ctx ra old tys tms db ns pending wait ptr ws goal.
    MAP val ws = ht_expected_term goal ==>
    hoare x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\
          read RIP s = word pc /\ read RBX s = ctx /\ read RDX s = word 0 /\
          read memory s = read memory old /\
          read (memory :> bytes64 (word_add ctx (word 152))) s = wait /\
          (wait = word 0 <=> pending = NONE) /\
          ht_sg_view ((pc+632)+69) stack ctx ptr ws tms s /\
          ht_at_end (pc+632) stack ctx ra tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_protected [(ht_visit_area stack,3145728)] old s /\
          ht_drive_verdict
            ([],goal)
            (ht_finish_state (tys,tms,db,ns,pending)) (read RAX s))`;;

let HT_SG_CLAIMS = prove
 (ht_sg_claims_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`word 0:int64`;`pc:num`] HT_CLAIMS_ENTRY) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  SUBGOAL_THEN `ht_at_end (pc+632) stack ctx ra tms db u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AT_END_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`wait:int64`;
                      `word(LENGTH(db:(term list#term)list)):int64`] HT_CLAIMS_END) THENL
   [UNDISCH_THEN `read memory s = read memory old` (K ALL_TAC) THEN
    UNDISCH_THEN `ht_at_end (pc+632) stack ctx ra tms db s`
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_end]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_END_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC; DISCH_TAC THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_CLAIMS_REJECT) THENL
     [UNDISCH_THEN `read memory s = read memory old` (K ALL_TAC) THEN
      UNDISCH_THEN `ht_at_end (pc+632) stack ctx ra tms db s`
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_end]) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_GOAL_FAIL_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_drive_verdict;ht_protected;READ_COMPONENT_COMPOSE]]] THEN
  SUBGOAL_THEN `~(LENGTH(db:(term list#term)list) = 0) /\ pending:ht_rule option = NONE`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_at_end (pc+632) stack ctx ra tms db v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AT_END_MEMORY THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_sg_view ((pc+632)+69) stack ctx ptr ws tms v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SG_VIEW_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`pc+632`;`stack:int64`;`ctx:int64`;`ra:int64`;`old:x86state`;
      `tms:term list`;`db:(term list#term)list`;`ptr:int64`;`ws:int16 list`;`goal:term`] HT_SG_END) THEN
  ASM_REWRITE_TAC[hoare;ht_drive_verdict;ht_finish_state] THEN DISCH_THEN(MP_TAC o SPEC `v:x86state`) THEN
  ASM_REWRITE_TAC[]);;
