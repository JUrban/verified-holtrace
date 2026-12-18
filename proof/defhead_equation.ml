(* The equality test is the same 119-byte code used by the pure
   inference rules. The name comparison adds 112 bytes. *)
needs "../../proof/defhead_return.ml";;
needs "../outer-proof/equations.ml";;

let ht_defeq_mc = new_definition
 `ht_defeq_mc = APPEND ht_equation_mc ht_defhead_mc`;;

let HT_DEFEQ_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_defeq_mc <=>
           bytes_loaded s (word pc) ht_equation_mc /\
           bytes_loaded s (word(pc+119)) ht_defhead_mc`,
  REWRITE_TAC[ht_defeq_mc;bytes_loaded_append;GSYM WORD_ADD;fst HT_EQUATION_EXEC]);;

let HT_DEFEQ_TYPE = prove
 (`!l rhs. ht_wt (l === rhs) ==> typeof l = typeof rhs`,
  REWRITE_TAC[equation;ht_wt;typeof;codomain;type_INJ] THEN MESON_TAC[]);;

let ht_defeq_spec =
 `!pc stack ra nb tb mb names types nodes p xs name c k packed tm.
    LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text name /\ ~(name = "") /\
    word_zx k:byte = word(ht_ascii c) /\ nodes (val(word_ushr packed 32)) tm ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_defeq_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RAX s = packed /\ read RDX s = mb /\ read RDI s = nb /\ read RSI s = p /\
          read R11 s = k /\ read RCX s = word(LENGTH xs) /\ ht_input s p xs /\
          ht_goal_graph nb tb mb names types nodes s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ names (val(read R14 s)) name /\
           ?rhs. tm = (Var (CONS c name) (typeof rhs) === rhs) /\
                 nodes (val(read R8 s)) rhs /\ types (val(read RCX s)) (typeof rhs)))
     ht_dh_post`;;

let HT_DEFEQ = prove
 (ht_defeq_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;HT_DEFEQ_BYTES;ht_dh_post] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let args = [`stack:int64`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] in
  MP_TAC(SPECL (`pc:num`::args @ [`packed:int64`;`tm:term`]) HT_EQUATION_NODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_EQ_HOLD)) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ht_dh_pass;ALL_TAC] THEN
  SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL (`pc+119`::args @ [`p:int64`;`xs:byte list`;`name:string`;`c:char`;`k:int64`;
           `read R8 t`;`l:term`;`read R9 t`]) HT_DEFHEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_mf_mem) THEN ASM_REWRITE_TAC ht_mf_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_dh_post;ht_claim_regs] THEN STRIP_TAC THEN
  ht_dh_pass THEN DISJ2_TAC THEN EXISTS_TAC `r:term` THEN
  SUBGOAL_THEN `ty = typeof r` SUBST_ALL_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `tm = (l === r)`;ASSUME `l = Var (CONS c name) ty`]) THEN
    ASM_MESON_TAC[HT_DEFEQ_TYPE;typeof];ASM_REWRITE_TAC[]]);;
