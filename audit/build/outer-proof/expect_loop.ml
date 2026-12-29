(* The remaining goal supplies a decreasing measure even when the term
   is a highly shared DAG. Invalid tokens and exhaustion can only reject. *)
needs "../outer-proof/expect_round.ml";;

let ht_ex_words = new_recursive_definition list_RECURSION
 `(ht_ex_words ptr [] s <=> T) /\
  (ht_ex_words ptr (CONS w ws) s <=>
    read (memory :> bytes16 ptr) s = w /\ ht_ex_words (word_add ptr (word 2)) ws s)`;;

let ht_ex_site = new_definition
 `ht_ex_site pc ctx stack ptr ws names types nodes s <=>
    nonoverlapping (word pc,316) (ht_visit_area stack,3145728) /\
    LENGTH ws < 2 EXP 64 /\
    !t. ht_protected [(ht_visit_area stack,3145728)] s t ==>
        bytes_loaded t (word pc) ht_expect_mc /\ ht_ex_graph ctx names types nodes t /\
        ht_ex_words ptr ws t`;;

let HT_EX_SITE = prove
 (`!pc ctx stack ptr ws names types nodes s.
    ht_ex_site pc ctx stack ptr ws names types nodes s ==>
      bytes_loaded s (word pc) ht_expect_mc /\ ht_ex_graph ctx names types nodes s /\
      ht_ex_words ptr ws s`,
  REWRITE_TAC[ht_ex_site;ht_protected] THEN MESON_TAC[]);;

let HT_EX_SITE_ADVANCE = prove
 (`!pc ctx stack ptr w ws names types nodes s t.
    ht_ex_site pc ctx stack ptr (CONS w ws) names types nodes s /\
    ht_protected [(ht_visit_area stack,3145728)] s t ==>
    ht_ex_site pc ctx stack (word_add ptr (word 2)) ws names types nodes t`,
  REWRITE_TAC[ht_ex_site;LENGTH;ht_ex_words] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN ASM_MESON_TAC[]);;

let ht_ex_exit = new_definition
 `ht_ex_exit pc stack s ok t <=>
    ht_protected [(ht_visit_area stack,3145728)] s t /\
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read RSP t = stack /\
    (read RIP t = word(pc+306) \/ ok /\ read RIP t = word(pc+300))`;;

let HT_EX_REJECT = prove
 (`!pc stack s ok.
    read RSP s = stack /\ read RIP s = word(pc+306)
    ==> eventually x86 (ht_ex_exit pc stack s ok) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ex_exit;ht_protected]);;

let HT_EX_EXHAUSTED = prove
 (`!pc ctx stack ptr ws s.
    bytes_loaded s (word pc) ht_expect_mc /\ LENGTH (ws:int16 list) < 2 EXP 64 /\
    ht_ex_ready pc ctx stack ptr (LENGTH ws) [] s ==>
    eventually x86 (ht_ex_exit pc stack s (MAP val ws = [])) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_ready;ht_ex_cursor] THEN STRIP_TAC THEN
  HT_CHAIN_TAC (MATCH_MP (SPECL [`pc:num`;`LENGTH(ws:int16 list)`] HT_EX_FINISH)
    (ASSUME `LENGTH(ws:int16 list) < 2 EXP 64`)) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ex_exit;ht_protected;READ_COMPONENT_COMPOSE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LENGTH_EQ_NIL;MAP]);;

let HT_EX_TRUNCATED = prove
 (`!pc ctx stack ptr h ps s ok.
    bytes_loaded s (word pc) ht_expect_mc /\ ht_ex_ready pc ctx stack ptr 0 (CONS h ps) s ==>
    eventually x86 (ht_ex_exit pc stack s ok) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ex_ready;ht_ex_cursor] THEN STRIP_TAC THEN
  HT_CHAIN_TAC (SPEC `pc:num` HT_EX_EMPTY) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ex_branch] o MATCH_MP HT_EX_BRANCH)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ex_exit;ht_protected;READ_COMPONENT_COMPOSE]);;

let ht_ex_loop_spec =
 `!ws pc ctx stack ptr names types nodes ps zs s.
    ht_ex_site pc ctx stack ptr ws names types nodes s /\
    ht_ex_ready pc ctx stack ptr (LENGTH ws) ps s /\
    ht_ex_refs names types nodes ps zs /\ LENGTH ps <= 393217 ==>
    eventually x86 (ht_ex_exit pc stack s (MAP val ws = zs)) s`;;

let HT_EX_LOOP = prove
 (ht_ex_loop_spec,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "site")
   (CONJUNCTS_THEN2 (LABEL_TAC "ready") (CONJUNCTS_THEN2 (LABEL_TAC "roots") ASSUME_TAC))) THEN
  USE_THEN "site" (fun h -> STRIP_ASSUME_TAC(MATCH_MP HT_EX_SITE h) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_ex_site] h)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `edge0:num#int64`
   (X_CHOOSE_THEN `rest:(num#int64)list` SUBST_ALL_TAC))
    (ISPEC `ps:(num#int64)list` list_CASES) THENL
   [USE_THEN "roots" (SUBST1_TAC o REWRITE_RULE[ht_ex_refs]) THEN
    MATCH_MP_TAC HT_EX_EXHAUSTED THEN MAP_EVERY EXISTS_TAC [`ctx:int64`;`ptr:int64`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_EX_TRUNCATED THEN MAP_EVERY EXISTS_TAC
      [`ctx:int64`;`ptr:int64`;`edge0:num#int64`;`rest:(num#int64)list`] THEN ASM_MESON_TAC[LENGTH];
    USE_THEN "roots" (SUBST1_TAC o REWRITE_RULE[ht_ex_refs]) THEN
    MATCH_MP_TAC HT_EX_EXHAUSTED THEN MAP_EVERY EXISTS_TAC [`ctx:int64`;`ptr:int64`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPEC `edge0:num#int64` (cases "prod")) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `i:int64` SUBST_ALL_TAC)) THEN
  HT_EX_THEN_TAC (SPECL [`pc:num`;`ctx:int64`;`stack:int64`;`ptr:int64`;`h:int16`;
     `LENGTH(t:int16 list)`;`names:num->string->bool`;`types:num->type->bool`;
     `nodes:num->term->bool`;`d:num`;`i:int64`;`rest:(num#int64)list`;`zs:num list`;
     `s:x86state`] HT_EX_ROUND) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_ex_words;LENGTH]) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ex_exit];
    ALL_TAC] THEN
  USE_THEN "site" (fun site -> FIRST_ASSUM(fun h ->
     ASSUME_TAC(MATCH_MP HT_EX_SITE_ADVANCE (CONJ site h)))) THEN
  FIRST_ASSUM (HT_EX_THEN_TAC o SPECL [`pc:num`;`ctx:int64`;`stack:int64`;
    `word_add ptr (word 2):int64`;`names:num->string->bool`;`types:num->type->bool`;
    `nodes:num->term->bool`;`qs:(num#int64)list`;`tail:num list`;`u:x86state`]) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN
  REWRITE_TAC[ht_ex_exit] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "last") (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ex_exit;MAP;CONS_11] THEN
  REMOVE_THEN "last" MP_TAC THEN
  UNDISCH_TAC `ht_protected [(ht_visit_area stack,3145728)] s u` THEN
  REWRITE_TAC[ht_protected] THEN MESON_TAC[]);;
