(* The last theorem must occupy precisely one cell. Its packed root is
   obtained from the archive and compared to the independently fixed goal. *)
needs "../outer-proof/specified_view.ml";;

let HT_SG_SITE_MEMORY = prove
 (`!pc ctx stack ptr ws names types nodes s t.
    read memory t = read memory s /\ ht_ex_site pc ctx stack ptr ws names types nodes s ==>
    ht_ex_site pc ctx stack ptr ws names types nodes t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_site;ht_protected;READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let ht_sg_end_spec =
 `!pc stack ctx ra old tms db ptr ws goal.
    ~(LENGTH db = 0) /\ MAP val ws = ht_expected_term goal ==>
    hoare x86
     (\s. ht_at_end pc stack ctx ra tms db s /\ read memory s = read memory old /\
          ht_sg_view (pc+69) stack ctx ptr ws tms s /\
          read RIP s = word pc /\ read RDI s = ctx /\ read RSI s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_protected [(ht_visit_area stack,3145728)] old s /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_lookup db 0 = SOME([],goal)))`;;

let HT_SG_END = prove
 (ht_sg_end_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "end") STRIP_ASSUME_TAC) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`word 0:int64`] HT_TARGET_ROUTE) THENL
   [USE_THEN "end" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_at_end]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  SUBGOAL_THEN `ht_at_end pc stack ctx ra tms db u /\
                ht_sg_view (pc+69) stack ctx ptr ws tms u` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC HT_AT_END_MEMORY;MATCH_MP_TAC HT_SG_VIEW_MEMORY] THEN
    EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_at_end;ht_proof_store;ht_sg_view;ht_sg_goal] THEN STRIP_TAC THEN
  MP_TAC (SPEC `LENGTH (db:(term list#term)list)` num_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  MP_TAC (INST [`raw:int64 list`,`ws:int64 list`;`u:x86state`,`s:x86state`]
    (SPEC_ALL HT_ARCHIVE_TARGET)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "last")) THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`slots:int64`;`cells:int64`;`ends:int64`;
    `i:num`;`used:num`;`ht_boundary ends i u`;
    `read (memory :> bytes64 (word_add cells (word(8*(used-1))))) u`;
    `ht_claim_word cells slots (used-1) u`] HT_TARGET_LOAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_archive] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_archive`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `LENGTH (db:(term list#term)list) = SUC i`]) THEN
    ASM_REWRITE_TAC[ht_claim_word];ALL_TAC] THEN
  UNDISCH_THEN `read RSP u = read RSP s` (K ALL_TAC) THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_TARGET_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC; DISCH_TAC THEN HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`]
      HT_TARGET_REJECT) THENL
     [UNDISCH_THEN `read memory u = read memory s` (K ALL_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ASSUME_TAC o MATCH_MP HT_GOAL_FAIL_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
      ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]]] THEN
  USE_THEN "last" (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC (SPECL [`pc+69`;`stack:int64`;`ctx:int64`;`ra:int64`;`ptr:int64`;`ws:int16 list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ht_claim_word cells slots (used-1) u`;`p:term`] HT_EXPECT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [SUBGOAL_THEN `ht_ex_site (pc+69) ctx stack ptr ws names types nodes v` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_SG_SITE_MEMORY THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    UNDISCH_THEN `read memory u = read memory s` (K ALL_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o
    REWRITE_RULE[ASSUME `MAP val (ws:int16 list) = ht_expected_term goal`;HT_EXPECT_INJ]) (LABEL_TAC "frame")) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REMOVE_THEN "frame" (MP_TAC o CONJUNCT2 o REWRITE_RULE[ht_visit_post]) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]);;
