(* The pending opcode and declaration views used at the call instruction.
   The private interval is accessible in the archive. The live theorem
   count still names the previous database. *)
needs "../outer-proof/assume_return.ml";;

let ht_validator = new_definition
 `ht_validator code tag <=>
    !pc stack ctx ra cells ends room limit tys tms db left right r h p.
      ht_saved_rule tys tms (LENGTH db) tag left right [] r ==>
      ensures x86
       (\s. bytes_loaded s (word pc) code /\
            read RIP s = word pc /\ read RDI s = ctx /\ read RSI s = word 1 /\
            read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
            ht_queued ctx tag left right s /\
            read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
            ht_goal_view ctx tms s /\
            ht_proof_store ctx cells ends room limit tms (CONS (h,p) db) s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_direct r db h p))
       (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_ASSUMPTION = prove
 (`ht_validator ht_assume_mc 85`,
  REWRITE_TAC[ht_validator;ht_saved_rule;ARITH_EQ;ht_queued;ht_goal_view;ht_proof_store;
              LENGTH;ensures] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:term` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cells:int64`;`ends:int64`;
    `used:num`;`tms:term list`;`db:(term list#term)list`;`slots:int64`;`types:num->type->bool`;
    `nodes:num->term->bool`;`ws:int64 list`;`LENGTH (db:(term list#term)list)`;
    `nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;`left:num`;`x:term`;
    `h:term list`;`p:term`] HT_ASSUME_RULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]]);;
