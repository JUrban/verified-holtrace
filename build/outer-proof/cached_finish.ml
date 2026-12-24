(* Validation and publication from the point after cache preparation. *)
needs "../outer-proof/cached_publish.ml";;

let ht_cached_validate_spec =
 `!pc stack layout classes tail code cells ends room limit keep q rest tys tms db ns pending xs ids h p.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    (!k. k < 256 ==> ht_cached_validator tail k) /\ LENGTH db < limit /\ ~(pending = NONE) /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. bytes_loaded s (word((pc+5422)+1807)) tail /\
          ht_indexed_view (FST layout) tms s /\
          read RIP s = word((pc+5422)+1807) /\ read RDI s = FST layout /\ read RSI s = word 1 /\
          read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word((pc+5422)+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
      (ht_t_finished pc stack layout classes code cells ends room limit keep q rest
         tys tms db ns pending xs)`;;

let ht_t_ctx = mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm));;

let HT_CACHED_VALIDATE = prove
 (ht_cached_validate_spec,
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
    `xs:num list`;`ids:num list`;`h:term list`;`p:term`] HT_CACHED_PUBLISH) THEN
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

let ht_pass_reject_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending xs.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    LENGTH db < limit ==>
    hoare x86
     (\s. read RIP s = word((pc+5422)+159) /\ read RAX s = word 0 /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s)
     (\s. ht_t_finished pc stack layout classes code cells ends room limit keep q rest
           tys tms db ns pending xs s /\ read RAX s = word 0)`;;

let HT_PASS_REJECT = prove
 (ht_pass_reject_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_setup] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_setup`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env`)) THEN
  MP_TAC (SPECL (ht_t_places @ [`LENGTH (db:(term list#term)list)`;`0`]) HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_place`)) THEN
  MP_TAC (SPECL [`pc+5422`;`stack:int64`;ht_t_ctx;`word(LENGTH (db:(term list#term)list)):int64`;
    `word 0:int64`;`word(pc+54):int64`] HT_CLAIMS_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[])
    (STRIP_ASSUME_TAC o MATCH_MP HT_PUBLISH_PROTECTED)) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_t_finished] THEN MATCH_MP_TAC (SPEC_ALL HT_T_FRAME) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_CHANGE THEN ASM_REWRITE_TAC[]);;

let ht_link_keep = new_definition
 `ht_link_keep pool layout tys tms keep s <=> keep s /\ ht_linked pool layout tys tms s`;;

let HT_LINK_ENV = prove
 (`!pc stack layout classes code cells ends room limit pool keep q rest tys tms s.
    ht_t_env pc stack layout classes code cells ends room limit
      (ht_link_keep pool layout tys tms keep) q rest tys tms s <=>
    ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
    ht_linked pool layout tys tms s`,
  REWRITE_TAC[ht_t_env;ht_link_keep] THEN MESON_TAC[]);;

let HT_LINK_SETUP = prove
 (`!pc stack layout classes code cells ends room limit pool keep q rest tys tms.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit)
    ==> ht_t_setup pc stack layout classes code cells ends room limit
          (ht_link_keep pool layout tys tms keep) q rest`,
  REWRITE_TAC[ht_t_setup;ht_link_keep] THEN MESON_TAC[HT_LINK_KEEP]);;

let ht_pc_continue_spec =
 `!pc stack layout classes tail code cells ends room limit pool keep q rest tys tms db ns pending xs.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_pc_place (pc+6439) (word_sub stack (word 16)) layout pool /\
    ht_pass_safe pc stack layout classes code cells ends room limit
       (ht_pc_writes (word_sub stack (word 16)) pool) /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    (!u v. ht_protected (ht_pc_writes (word_sub stack (word 16)) pool) u v ==>
           keep u ==> keep v) /\
    code = APPEND ht_precache_mc tail /\ (!k. k < 256 ==> ht_cached_validator tail k)
    ==> ht_t_continue pc stack layout classes code cells ends room limit
          (ht_link_keep pool layout tys tms keep) q rest tys tms db ns pending xs
          (\t. ht_t_finished pc stack layout classes code cells ends room limit keep q rest
                 tys tms db ns pending xs t /\
               (read RAX t = word 0 \/ ht_linked pool layout tys tms t))`;;

let HT_PC_CONTINUE = prove
 (ht_pc_continue_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_t_continue;hoare;HT_LINK_ENV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env;ASSUME `code = APPEND ht_precache_mc tail`;
       bytes_loaded_append;fst HT_PRECACHE_EXEC] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env`)) THEN
  MP_TAC(SPECL [`pc+6439`;`word_sub stack (word 16):int64`;mk_var("layout",type_of ht_layout_tm);
     mk_var("pool",type_of ht_projection_tm);`tys:type list`;`tms:term list`;
     `word((pc+5422)+159):int64`] HT_PC_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+5422)+1017=pc+6439`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "projected") STRIP_ASSUME_TAC) THEN
  let pool = mk_var("pool",type_of ht_projection_tm) in
  let writes = mk_icomb(mk_icomb(`ht_pc_writes`,`word_sub stack (word 16):int64`),pool) in
  MP_TAC(SPECL (ht_t_places @ ht_t_payload @
       [`h:term list`;`p:term`;`s:x86state`;`t:x86state`;writes]) HT_PASS_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REMOVE_THEN "projected" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC (SPEC_ALL HT_PASS_REJECT) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
     [ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 =
                                 word_sub s (word 8)`];
      GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env;ASSUME `code = APPEND ht_precache_mc tail`;
       bytes_loaded_append;fst HT_PRECACHE_EXEC] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env` && rand(concl th) = `t:x86state`)) THEN
  let linked = list_mk_comb(`ht_link_keep`,[mk_var("pool",type_of ht_projection_tm);
    mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;`keep:x86state->bool`]) in
  MP_TAC (INST [linked,`keep:x86state->bool`] (SPEC_ALL HT_CACHED_VALIDATE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE
       (MATCH_MP_TAC HT_LINK_SETUP THEN ASM_REWRITE_TAC[]));DISCH_THEN HT_CALL_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD;ARITH_RULE `(pc+6439)+790 = (pc+5422)+1807`]) THEN
    ASM_REWRITE_TAC[HT_LINK_ENV;ARITH_RULE `(pc+6439)+790 = (pc+5422)+1807`];
    GEN_TAC THEN REWRITE_TAC[ht_t_finished;HT_LINK_ENV] THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;
