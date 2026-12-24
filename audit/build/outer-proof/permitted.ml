(* A read-only validator can rely on the result of the precheck
   for the actual pending rule. Existing validators lift directly. *)
needs "../outer-proof/free_run.ml";;

let ht_permitted_validator = new_definition
 `ht_permitted_validator code tag <=>
    !pc stack ctx ra cells ends room limit tys tms db left right r h p.
      ht_saved_rule tys tms (LENGTH db) tag left right [] r /\ ht_permitted db (SOME r) ==>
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

let HT_PERMITTED_EXTEND = prove
 (`!head tail k. ht_permitted_validator head k ==> ht_permitted_validator (APPEND head tail) k`,
  REWRITE_TAC[ht_permitted_validator;ensures;bytes_loaded_append] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "first") THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "first" (fun th -> FIRST_ASSUM (fun h -> MATCH_MP_TAC
     (SPEC `s:x86state` (MATCH_MP (SPEC_ALL th) h)))) THEN ASM_REWRITE_TAC[]);;

let HT_PERMITTED_SKIP = prove
 (`!head tail k. ht_skip_validator head k /\ ht_permitted_validator tail k
    ==> ht_permitted_validator (APPEND head tail) k`,
  REWRITE_TAC[ht_skip_validator;ht_permitted_validator;bytes_loaded_append] THEN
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


let HT_PERMITTED_LIFT = prove
 (`!code k. ht_cached_validator code k ==> ht_permitted_validator code k`,
  REWRITE_TAC[ht_cached_validator;ht_permitted_validator] THEN MESON_TAC[]);;
