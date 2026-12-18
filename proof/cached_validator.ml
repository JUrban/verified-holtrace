(* Validators after successful projection retain the archive, the cache
   and the declarations. They may require the full alpha comparison view. *)
needs "../../proof/refl_result.ml";;
needs "../../proof/unary.ml";;

let ht_indexed_view = new_definition
 `ht_indexed_view ctx tms s <=>
    LENGTH tms < 2 EXP 64 /\
    ?nb tb mb names types nodes slots ws.
       read (memory :> bytes64 ctx) s = nb /\
       read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
       read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
       read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
       ht_goal_graph nb tb mb names types nodes s /\ ht_complete ctx nodes s /\
       ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s`;;

let ht_cached_validator = new_definition
 `ht_cached_validator code tag <=>
    !pc stack ctx ra cells ends room limit tys tms db left right r h p.
      ht_saved_rule tys tms (LENGTH db) tag left right [] r ==>
      ensures x86
       (\s. bytes_loaded s (word pc) code /\
            read RIP s = word pc /\ read RDI s = ctx /\ read RSI s = word 1 /\
            read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
            ht_queued ctx tag left right s /\
            read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
            ht_indexed_view ctx tms s /\
            ht_proof_store ctx cells ends room limit tms (CONS (h,p) db) s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_direct r db h p))
       (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_CACHED_EXTEND = prove
 (`!head tail k. ht_cached_validator head k ==> ht_cached_validator (APPEND head tail) k`,
  REWRITE_TAC[ht_cached_validator;ensures;bytes_loaded_append] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "first") THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "first" (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC
     (SPEC `s:x86state` (MATCH_MP (SPEC_ALL th) h)))) THEN ASM_REWRITE_TAC[]);;

let HT_CACHED_MEMORY = prove
 (`!ctx tms db cells ends room limit s t.
    read memory t = read memory s /\ ht_indexed_view ctx tms s /\
    ht_proof_store ctx cells ends room limit tms db s
    ==> ht_indexed_view ctx tms t /\ ht_proof_store ctx cells ends room limit tms db t`,
  REWRITE_TAC[ht_indexed_view;ht_complete;ht_goal_graph;ht_storage;ht_chain;ht_proof_store;ht_archive;
              ht_interval;ht_arena;ht_boundary;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[]);;

let HT_CACHED_SKIP = prove
 (`!head tail k. ht_skip_validator head k /\ ht_cached_validator tail k
    ==> ht_cached_validator (APPEND head tail) k`,
  REWRITE_TAC[ht_skip_validator;ht_cached_validator;bytes_loaded_append] THEN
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
      HT_CACHED_MEMORY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_queued;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM WORD_ADD]) THEN
    ASM_REWRITE_TAC[ht_queued;bytes_loaded;READ_COMPONENT_COMPOSE;GSYM WORD_ADD];
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs]]);;

let HT_REFL_VALIDATOR = prove
 (`ht_cached_validator ht_refl_mc 82`,
  REWRITE_TAC[ht_cached_validator;ht_saved_rule;ARITH_EQ;ht_queued;ht_indexed_view;ht_proof_store;
              LENGTH;ensures] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:term` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cells:int64`;`ends:int64`;
    `used:num`;`tms:term list`;`db:(term list#term)list`;`slots:int64`;`types:num->type->bool`;
    `nodes:num->term->bool`;`ws:int64 list`;`LENGTH (db:(term list#term)list)`;
    `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`left:num`;`x:term`;
    `h:term list`;`p:term`;`word 82:int64`] HT_REFL_RULE) THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]]);;

let HT_INDEXED_VIEW = prove
 (`!ctx tms s. ht_indexed_view ctx tms s ==> ht_goal_view ctx tms s`,
  REWRITE_TAC[ht_indexed_view;ht_goal_view] THEN MESON_TAC[]);;

let HT_VALIDATOR_CACHED = prove
 (`!code k. ht_validator code k ==> ht_cached_validator code k`,
  REWRITE_TAC[ht_validator;ht_cached_validator;ensures] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "plain") THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "plain" (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC
     (SPEC `s:x86state` (MATCH_MP (SPEC_ALL th) h)))) THEN ASM_SIMP_TAC[HT_INDEXED_VIEW]);;

let HT_REFL_SKIP = prove
 (`!k. ~(word k:int64 = word 82) ==> ht_skip_validator ht_refl_mc k`,
  REWRITE_TAC[ht_skip_validator;fst HT_REFL_EXEC] THEN REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`ctx:int64`;`word k:int64`] HT_REFL_ROUTE) THEN
  ASM_REWRITE_TAC[]);;

let ht_cached_tail_mc = new_definition
 `ht_cached_tail_mc = APPEND ht_refl_mc ht_unary_validator_mc`;;

let HT_CACHED_TAIL = prove
 (`!k. k < 256 ==> ht_cached_validator ht_cached_tail_mc k`,
  REWRITE_TAC[ht_cached_tail_mc] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `k = 82` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CACHED_EXTEND THEN ACCEPT_TAC HT_REFL_VALIDATOR;
    MATCH_MP_TAC HT_CACHED_SKIP THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_REFL_SKIP THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`;ARITH_RULE `82 < 2 EXP 64`];
      MATCH_MP_TAC HT_VALIDATOR_CACHED THEN MATCH_MP_TAC HT_UNARY_VALIDATOR THEN
      ASM_REWRITE_TAC[]]]);;
