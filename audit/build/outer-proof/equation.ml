(* Decode a typed equality into the IDs of its two operands. *)
needs "../outer-proof/validator.ml";;

let ht_equation_mc = define_assert_from_elf "ht_equation_mc" "../equation.o"
 ([0x48;0xc1;0xe8;0x20;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;
   0x8b;0x04;0x02;0x49;0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;
   0xfa;0x02;0x75;0x58;0x41;0x89;0xc1;0x41;0x81;0xe1;0xff;0xff;
   0xff;0x7f;0x48;0xc1;0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;0x48;
   0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;0x04;0x02;0x49;0x89;
   0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;0x02;0x75;0x2d;0x41;
   0x89;0xc0;0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;
   0x1f;0x25;0xff;0xff;0xff;0x7f;0x48;0xff;0xc8;0x48;0xc1;0xe0;
   0x04;0x48;0x8b;0x04;0x02;0x48;0xc1;0xe8;0x1f;0x41;0xba;0x00;
   0x00;0x00;0x80;0x4c;0x39;0xd0;0x74;0x03;0x31;0xc0;0xc3] );;

let HT_EQUATION_EXEC = X86_MK_EXEC_RULE ht_equation_mc;;

let ht_equation_reads = new_definition
 `ht_equation_reads mb packed outer inner eqk s <=>
    read (memory :> bytes64 (ht_key_addr mb (word_ushr packed 32))) s = outer /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 outer))) s = inner /\
    read (memory :> bytes64 (ht_key_addr mb (ht_hi31 inner))) s = eqk`;;

let ht_equation_test = new_definition
 `ht_equation_test (outer:int64) (inner:int64) (eqk:int64) <=>
    word_ushr outer 62 = word 2 /\ word_ushr inner 62 = word 2 /\
    word_ushr eqk 31 = word 2147483648`;;

let ht_equation_code_spec =
 `!pc stack ra mb packed outer inner eqk. ensures x86
     (\s. bytes_loaded s (word pc) ht_equation_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDX s = mb /\ read RAX s = packed /\
          ht_equation_reads mb packed outer inner eqk s)
     (\s. if ht_equation_test outer inner eqk
          then read RIP s = word(pc + 119) /\ read RSP s = stack /\
               read R8 s = ht_lo31 inner /\ read R9 s = ht_lo31 outer
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_equation_branch_tac i cond =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC cond THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_EQUATION_EXEC [i] THENL
   [ALL_TAC; X86_STEPS_TAC HT_EQUATION_EXEC [i+1;i+2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_equation_test]];;

let HT_EQUATION_CODE = prove
 (ht_equation_code_spec,
  REWRITE_TAC[SOME_FLAGS;ht_equation_reads;ht_key_addr;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_EQUATION_EXEC (1--7) THEN
  ht_equation_branch_tac 8 `word_ushr (outer:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_EQUATION_EXEC (9--18) THEN
  ht_equation_branch_tac 19 `word_ushr (inner:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_EQUATION_EXEC (20--29) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_GOAL_ZX]) THEN
  ht_equation_branch_tac 30 `word_ushr (eqk:int64) 31 = word 2147483648` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_equation_test;ht_lo31]);;

let HT_VIEW_KEY = prove
 (`!nb tb mb names types nodes s id t k.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val id) t /\
    read (memory :> bytes64 (ht_key_addr mb id)) s = k
    ==> ht_key names types nodes k t`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`ht_key names types`;`nodes:num->term->bool`;`ts:int64 list`;
    `id:int64`;`t:term`;`mb:int64`;`s:x86state`;`k:int64`] HT_GRAPH_FETCH) THEN
  ASM_REWRITE_TAC[]);;

let HT_VIEW_CODES = prove
 (`!nb tb mb names types nodes s.
    ht_goal_graph nb tb mb names types nodes s ==> ht_codes nodes`,
  REWRITE_TAC[ht_goal_graph;HT_DAG_GRAPH;ht_graph] THEN MESON_TAC[]);;

let HT_VIEW_EQUATION = prove
 (`!p l r ty. ht_wt p /\ p = Comb (Comb (Equal ty) l) r
    ==> p = (l === r) /\ typeof p = Bool`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[ht_wt;typeof;codomain;type_INJ;equation] THEN MESON_TAC[]);;

let HT_EQUATION_EXACT = prove
 (`!nb tb mb names types nodes s p packed outer inner eqk.
    ht_goal_graph nb tb mb names types nodes s /\ nodes (val(word_ushr packed 32)) p /\
    ht_equation_reads mb packed outer inner eqk s /\ ht_equation_test outer inner eqk ==>
    ht_wt p /\ typeof p = Bool /\
    ?l r. p = (l === r) /\ nodes (val(ht_lo31 inner)) l /\ nodes (val(ht_lo31 outer)) r`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let graph,tail = CONJ_PAIR th in
    let root,lasts = CONJ_PAIR tail in
    let [o1;o2;o3] = CONJUNCTS (REWRITE_RULE[ht_equation_reads] (CONJUNCT1 lasts)) in
    let [t1;t2;t3] = CONJUNCTS (REWRITE_RULE[ht_equation_test] (CONJUNCT2 lasts)) in
    let key n k = MATCH_MP HT_VIEW_KEY (CONJ graph (CONJ n k)) in
    let app n k tag = MATCH_MP HT_KEY_APP (CONJ (key n k) tag) in
    let n = root in
    ASSUME_TAC (CONJUNCT1(REWRITE_RULE[ht_key] (key n o1))) THEN
    X_CHOOSE_THEN `partial:term` (X_CHOOSE_THEN `r:term`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "partial") ASSUME_TAC)))
       (app n o1 t1) THEN
    USE_THEN "partial" (fun v -> X_CHOOSE_THEN `prim:term` (X_CHOOSE_THEN `l:term`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "prim") ASSUME_TAC)))
       (app v o2 t2)) THEN
    USE_THEN "prim" (fun v -> X_CHOOSE_THEN `ty:type` STRIP_ASSUME_TAC
       (MATCH_MP HT_KEY_EQUAL (CONJ (key v o3) t3)))) THEN
  SUBGOAL_THEN `p = (l === r) /\ typeof p = Bool` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_VIEW_EQUATION) THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;

let HT_EQUATION_READS = prove
 (`!mb packed s. ?outer inner eqk. ht_equation_reads mb packed outer inner eqk s`,
  REWRITE_TAC[ht_equation_reads] THEN REPEAT GEN_TAC THEN
  MAP_EVERY (fun i -> W(fun (_,w) ->
    let _,body = strip_exists w in
    EXISTS_TAC (lhand(el i (conjuncts body))))) [0;1;2] THEN REWRITE_TAC[]);;

let ht_equation_spec =
 `!pc stack ra nb tb mb names types nodes packed p.
    ht_reference types nodes p packed ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_equation_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDX s = mb /\ read RAX s = packed /\ ht_goal_graph nb tb mb names types nodes s)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          (read RIP s = word(pc + 119) /\ read RSP s = stack /\ ht_wt p /\ typeof p = Bool /\
            ?l r. p = (l === r) /\ nodes (val(read R8 s)) l /\ nodes (val(read R9 s)) r))
     (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let ht_equation_node_spec =
  let args,body = strip_forall ht_equation_spec in
  list_mk_forall(args,mk_imp
    (`(nodes:num->term->bool) (val(word_ushr (packed:int64) 32)) p`,rand body));;

let HT_EQUATION_NODE = prove
 (ht_equation_node_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC (SPEC_ALL HT_EQUATION_READS) THEN
  HT_CHAIN_TAC (SPEC_ALL HT_EQUATION_CODE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MP_TAC (SPEC_ALL HT_EQUATION_EXACT) THEN ASM_REWRITE_TAC[]);;

let HT_EQUATION = prove
 (ht_equation_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(nodes:num->term->bool) (val(word_ushr (packed:int64) 32)) p` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_GOAL_ROOT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ensures](SPEC_ALL HT_EQUATION_NODE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN ASM_REWRITE_TAC[]);;
