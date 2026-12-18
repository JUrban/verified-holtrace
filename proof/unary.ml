(* Compose the three machine validators with a rejecting last case. *)
needs "../../proof/rb_return.ml";;

let ht_deny_mc = define_assert_from_elf "ht_deny_mc" "../deny.o"
 ([0x31;0xc0;0xc3] );;

let HT_DENY_EXEC = X86_MK_EXEC_RULE ht_deny_mc;;

let HT_DENY = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_deny_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_DENY_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_DENY_VALIDATOR = prove
 (`!k. ht_validator ht_deny_mc k`,
  REWRITE_TAC[ht_validator;ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN HT_CHAIN_TAC (SPEC_ALL HT_DENY) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_ASSUME_REJECT_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;

let HT_VALIDATOR_EXTEND = prove
 (`!head tail k. ht_validator head k ==> ht_validator (APPEND head tail) k`,
  REWRITE_TAC[ht_validator;ensures;bytes_loaded_append] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "first") THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "first" (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC
     (SPEC `s:x86state` (MATCH_MP (SPEC_ALL th) h)))) THEN ASM_REWRITE_TAC[]);;

let ht_skip_validator = new_definition
 `ht_skip_validator head k <=>
    !pc ctx. ensures x86
     (\s. bytes_loaded s (word pc) head /\ read RIP s = word pc /\
          read RDI s = ctx /\ read (memory :> bytes64 (word_add ctx (word 152))) s = word k)
     (\s. read RIP s = word(pc + LENGTH head))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_VALIDATOR_MEMORY = prove
 (`!ctx tms db cells ends room limit s t.
    read memory t = read memory s /\ ht_goal_view ctx tms s /\
    ht_proof_store ctx cells ends room limit tms db s
    ==> ht_goal_view ctx tms t /\ ht_proof_store ctx cells ends room limit tms db t`,
  REWRITE_TAC[ht_goal_view;ht_goal_graph;ht_storage;ht_chain;ht_proof_store;ht_archive;
              ht_interval;ht_arena;ht_boundary;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let HT_VALIDATOR_SKIP = prove
 (`!head tail k. ht_skip_validator head k /\ ht_validator tail k
    ==> ht_validator (APPEND head tail) k`,
  REWRITE_TAC[ht_skip_validator;ht_validator;bytes_loaded_append] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "skip") (LABEL_TAC "next")) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_queued] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_queued`)) THEN
  USE_THEN "skip" (HT_CHAIN_TAC o SPEC_ALL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  USE_THEN "next" (fun th -> FIRST_ASSUM (fun h -> HT_CHAIN_TAC (MATCH_MP
    (SPECL [`pc + LENGTH (head:byte list)`;`stack:int64`;`ctx:int64`;`ra:int64`;`cells:int64`;
       `ends:int64`;`room:num`;`limit:num`;`tys:type list`;`tms:term list`;
       `db:(term list#term)list`;`left:num`;`right:num`;`r:ht_rule`;`h:term list`;`p:term`] th) h))) THENL
   [MP_TAC (SPECL [`ctx:int64`;`tms:term list`;`CONS (h,p) (db:(term list#term)list)`;
      `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`s:x86state`;`u:x86state`]
      HT_VALIDATOR_MEMORY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_queued;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM WORD_ADD]) THEN
    ASM_REWRITE_TAC[ht_queued;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM WORD_ADD];
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs]]);;

let HT_ASSUME_SKIP = prove
 (`!k. ~(word k:int64 = word 85) ==> ht_skip_validator ht_assume_mc k`,
  REWRITE_TAC[ht_skip_validator;fst HT_ASSUME_EXEC] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`word k:int64`] HT_ASSUME_ROUTE) THEN
  ASM_REWRITE_TAC[]);;

let HT_RB_SKIP = prove
 (`!k. ~(word k:int64 = word 82) /\ ~(word k:int64 = word 66)
    ==> ht_skip_validator ht_rb_mc k`,
  REWRITE_TAC[ht_skip_validator;fst HT_RB_EXEC] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`word k:int64`] HT_RB_ROUTE) THEN
  ASM_REWRITE_TAC[]);;

let ht_unary_validator_mc = new_definition
 `ht_unary_validator_mc = APPEND ht_assume_mc (APPEND ht_rb_mc ht_deny_mc)`;;

let HT_UNARY_VALIDATOR = prove
 (`!k. k < 256 ==> ht_validator ht_unary_validator_mc k`,
  REWRITE_TAC[ht_unary_validator_mc] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `k = 85` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VALIDATOR_EXTEND THEN ACCEPT_TAC HT_ASSUMPTION;
    MATCH_MP_TAC HT_VALIDATOR_SKIP THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_ASSUME_SKIP THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`;ARITH_RULE `85 < 2 EXP 64`];
      ALL_TAC]] THEN
  ASM_CASES_TAC `k = 82` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VALIDATOR_EXTEND THEN ACCEPT_TAC HT_REFLEXIVITY;
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 66` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VALIDATOR_EXTEND THEN ACCEPT_TAC HT_BETA_VALIDATOR;
    ALL_TAC] THEN
  MATCH_MP_TAC HT_VALIDATOR_SKIP THEN REWRITE_TAC[HT_DENY_VALIDATOR] THEN
  MATCH_MP_TAC HT_RB_SKIP THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`;
    ARITH_RULE `82 < 2 EXP 64`;ARITH_RULE `66 < 2 EXP 64`]);;
