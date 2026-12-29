(* The 241-byte precheck shifts the validator table to offset 2048
   from the start of the claim handler. Carry its result through the
   proof of publication. *)
needs "../outer-proof/permitted.ml";;
needs "../outer-proof/cached_finish.ml";;

let ht_permitted_call_spec =
 `!pc stack ctx ra cells ends room limit code tys tms db ns pending xs ids h p.
    (!k. k < 256 ==> ht_permitted_validator code k) /\
    ht_permitted db pending /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) code /\
          read RIP s = word pc /\ read RDI s = ctx /\ read RSI s = word 1 /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          ht_stash ctx (tys,tms,db,ns,pending) [] s /\
          ~(read (memory :> bytes64 (word_add ctx (word 152))) s = word 0) /\
          ht_indexed_view ctx tms s /\
          ht_proof_store ctx cells ends room limit tms (CONS (h,p) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_set_advance (CONS 116 xs) (tys,tms,db,ns,pending) =
              SOME(tys,tms,CONS (h,p) db,ns,NONE)))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_PERMITTED_CALL = prove
 (ht_permitted_call_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "validator") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_stash ctx (tys,tms,db,ns,pending) [] s` THEN
  ASM_REWRITE_TAC[ht_stash] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_permitted db (SOME r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  USE_THEN "validator" (fun v ->
    let contract = REWRITE_RULE[ht_permitted_validator] (MATCH_MP v (ASSUME `k < 256`)) in
    FIRST_ASSUM (fun h -> HT_CHAIN_TAC (MATCH_MP
      (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cells:int64`;`ends:int64`;
       `room:num`;`limit:num`;`tys:type list`;`tms:term list`;`db:(term list#term)list`;
       `x:num`;`y:num`;`r:ht_rule`;`h:term list`;`p:term`] contract) (CONJ h (ASSUME `ht_permitted db (SOME r)`))))) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC (SPEC_ALL HT_DIRECT_CLAIM) THEN ASM_REWRITE_TAC[]);;

let ht_permitted_publish_spec =
 `!pc stack ctx ra cells ends room limit code tys tms db ns pending xs ids h p.
    (!k. k < 256 ==> ht_permitted_validator code k) /\
    nonoverlapping (ctx,216) (word pc,LENGTH ht_claims_mc) /\
    nonoverlapping (ctx,216) (word_sub stack (word 8),16) /\
    SUC (LENGTH db) < 2 EXP 64 /\
    ht_permitted db pending /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_claims_mc /\ bytes_loaded s (word(pc+2048)) code /\
          read RIP s = word(pc+2048) /\ read RDI s = ctx /\ read RSI s = word 1 /\
          read RBX s = ctx /\ read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          read (memory :> bytes64 stack) s = ra /\
          ht_stash ctx (tys,tms,db,ns,pending) [] s /\
          ~(read (memory :> bytes64 (word_add ctx (word 152))) s = word 0) /\
          ht_indexed_view ctx tms s /\
          ht_proof_store ctx cells ends room limit tms (CONS (h,p) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_set_advance (CONS 116 xs) (tys,tms,db,ns,pending) =
              SOME(tys,tms,CONS (h,p) db,ns,NONE) /\
            ht_stash ctx (tys,tms,CONS (h,p) db,ns,NONE) [] s))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_claim_changes ctx) s t)`;;

let HT_PERMITTED_PUBLISH = prove
 (ht_permitted_publish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc+2048`;`word_sub stack (word 16):int64`;`ctx:int64`;`word(pc+159):int64`;
    `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`code:byte list`;`tys:type list`;
    `tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;`pending:ht_rule option`;
    `xs:num list`;`ids:num list`;`h:term list`;`p:term`] HT_PERMITTED_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "valid")))
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`word (LENGTH (db:(term list#term)list)):int64`;
    `read RAX u`;`ra:int64`] HT_CLAIMS_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs;bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "published")))
    (STRIP_ASSUME_TAC o MATCH_MP HT_PUBLISH_PROTECTED)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [REMOVE_THEN "published" MP_TAC THEN REMOVE_THEN "valid" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD;GSYM ADD1]) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_stash;LENGTH;GSYM WORD_ADD;GSYM ADD1];
    MATCH_MP_TAC HT_PARSE_PRE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_permitted_validate_spec =
 `!pc stack layout classes tail code cells ends room limit keep q rest tys tms db ns pending xs ids h p.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    (!k. k < 256 ==> ht_permitted_validator tail k) /\ LENGTH db < limit /\ ~(pending = NONE) /\
    ht_permitted db pending /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. bytes_loaded s (word((pc+5422)+2048)) tail /\
          ht_indexed_view (FST layout) tms s /\
          read RIP s = word((pc+5422)+2048) /\ read RDI s = FST layout /\ read RSI s = word 1 /\
          read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word((pc+5422)+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
      (ht_t_finished pc stack layout classes code cells ends room limit keep q rest
         tys tms db ns pending xs)`;;

let HT_PERMITTED_VALIDATE = prove
 (ht_permitted_validate_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_setup] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_setup`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env`)) THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;mk_var("layout",type_of ht_layout_tm);
     `classes:int64`;`code:byte list`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
     `LENGTH (db:(term list#term)list)`;`0`] HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_place;ht_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_place`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  MP_TAC (SPECL [`pc+5422`;`stack:int64`;ht_t_ctx;`word(pc+54):int64`;
    `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`tail:byte list`;`tys:type list`;
    `tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;`pending:ht_rule option`;
    `xs:num list`;`ids:num list`;`h:term list`;`p:term`] HT_PERMITTED_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "result")))
    STRIP_ASSUME_TAC) THEN
  MP_TAC (SPEC_ALL HT_T_FRAME) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_CHANGE THEN ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_t_finished] THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "result" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`h:term list`;`p:term`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_STORE_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;mk_icomb(`ht_claim_changes`,ht_t_ctx)] THEN ASM_REWRITE_TAC[]);;
