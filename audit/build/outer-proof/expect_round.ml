(* The work list represents the as-yet-unvisited part of the actual
   theorem. Every successful advance removes exactly one token. *)
needs "../outer-proof/expect_next.ml";;

let HT_EX_THEN = prove
 (`!a post goal s. (a ==> eventually x86 post s) ==>
    a /\ (!t. post t ==> eventually x86 goal t) ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM EVENTUALLY_IMP_EVENTUALLY] THEN ASM_MESON_TAC[]);;

let HT_EX_THEN_TAC th =
  MATCH_MP_TAC (BETA_RULE (MATCH_MP HT_EX_THEN th)) THEN CONJ_TAC;;

let HT_EX_APPEND = prove
 (`!names types nodes ps qs xs ys.
   ht_ex_refs names types nodes ps xs /\ ht_ex_refs names types nodes qs ys ==>
   ht_ex_refs names types nodes (APPEND ps qs) (APPEND xs ys)`,
  REPEAT GEN_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`xs:num list`;`ps:(num#int64)list`] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_ex_refs] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN ASM_MESON_TAC[]);;

let ht_ex_round_spec =
 `!pc ctx stack ptr w n names types nodes d i ps zs s.
    SUC n < 2 EXP 64 /\ LENGTH ps <= 393216 /\
    nonoverlapping (word pc,316) (ht_visit_area stack,3145728) /\
    ht_ex_refs names types nodes (CONS (d,i) ps) zs /\
    bytes_loaded s (word pc) ht_expect_mc /\ ht_ex_graph ctx names types nodes s /\
    read (memory :> bytes16 ptr) s = w /\
    ht_ex_ready pc ctx stack ptr (SUC n) (CONS (d,i) ps) s ==>
    eventually x86
      (\t. ht_protected [(ht_visit_area stack,3145728)] s t /\
           read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
           read RSP t = stack /\
           (read RIP t = word(pc+306) \/
            ?qs tail. zs = CONS (val w) tail /\
                ht_ex_refs names types nodes qs tail /\ LENGTH qs <= 393217 /\
                ht_ex_ready pc ctx stack (word_add ptr (word 2)) n qs t)) s`;;

let HT_EX_ROUND = prove
 (ht_ex_round_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_refs;ht_ex_ready;FST;SND] THEN STRIP_TAC THEN
  let key = `ht_ex_read ctx d i s` in
  MP_TAC(SPECL [`pc:num`;`d:num`;`i:int64`;`ys:num list`] (REWRITE_RULE[ht_ex_graph]
    (ASSUME `ht_ex_graph ctx names types nodes s`))) THEN
  ASM_REWRITE_TAC[ht_ex_expand] THEN
  DISCH_THEN(X_CHOOSE_THEN `tok:num` (X_CHOOSE_THEN `kids:(num#int64)list`
    (X_CHOOSE_THEN `tail:num list` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "map") ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`stack:int64`;`ptr:int64`;`n:num`;
    `LENGTH(ps:(num#int64)list)`;`d:num`;`i:int64`;key;`tok:num`;
    `kids:(num#int64)list`;`w:int16`;`read memory s`;`s:x86state`] HT_EX_PEEK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL [ASM_REWRITE_TAC[ht_claim_regs];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  USE_THEN "map" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ex_map]) THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`stack:int64`;`word_add ptr (word 2):int64`;`n:num`;
    `LENGTH(ps:(num#int64)list)`;`tok:num`;`kids:(num#int64)list`;
    `w:int16`;`read memory s`;`s:x86state`] HT_EX_CHECK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN REWRITE_TAC[ht_claim_regs] THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_ex_cursor]) THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`stack:int64`;`word_add ptr (word 2):int64`;`n:num`;
      `kids:(num#int64)list`;`ps:(num#int64)list`] HT_EX_MOVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_EX_FITS);ALL_TAC] THEN
  DISCH_THEN(HT_EX_THEN_TAC o SPEC `v:x86state` o REWRITE_RULE[ht_ex_move]) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC HT_EX_STACK_MEM THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  BETA_TAC THEN (CONJ_TAC THENL
    [UNDISCH_TAC `ht_protected [(ht_visit_area stack,3145728)] v t` THEN
     ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ASM_REWRITE_TAC[]]) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`APPEND kids ps:(num#int64)list`;`APPEND tail zs':num list`] THEN
  ASM_SIMP_TAC[APPEND;HT_EX_APPEND]);;
