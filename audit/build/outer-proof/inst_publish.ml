(* Publishing a validated claim no longer requires the operand array.
   On failure the candidate in the private slot can be discarded. *)
needs "../outer-proof/inst_stage.ml";;

let ht_ic_done = new_definition
 `ht_ic_done pc stack layout classes code cells ends room limit base cap keep q rest
      tys tms db ns pending xs pool s <=>
    read RIP s = word(pc + 54) /\ read RSP s = word_add stack (word 8) /\
    ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_linked pool layout tys tms s /\
     ?h p. ht_set_advance (CONS 116 xs) (tys,tms,db,ns,pending) =
             SOME(tys,tms,CONS (h,p) db,ns,NONE) /\
           ht_stash (FST layout) (tys,tms,CONS (h,p) db,ns,NONE) [] s /\
           ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)`;;

let ht_ic_publish_spec =
 `!pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending xs pool h p.
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    LENGTH db < limit ==>
    hoare x86
     (\s. read RIP s = word((pc+5990)+159) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_set_advance (CONS 116 xs) (tys,tms,db,ns,pending) =
              SOME(tys,tms,CONS (h,p) db,ns,NONE) /\
            ht_linked pool layout tys tms s /\
            ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s))
     (ht_ic_done pc stack layout classes code cells ends room limit base cap keep q rest
         tys tms db ns pending xs pool)`;;

let HT_IC_PUBLISH = prove
 (ht_ic_publish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "valid"))))) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ic_place] o CONJUNCT1 o REWRITE_RULE[ht_ic_setup] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_setup`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env`)) THEN
  MP_TAC (SPECL (ht_ic_nominal @ [`LENGTH (db:(term list#term)list)`;`0`]) HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_place;ARITH_RULE `(pc+568)+5422 = pc+5990`] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_place`)) THEN
  MP_TAC (SPECL [`pc+5990`;`stack:int64`;ht_t_ctx;`word (LENGTH (db:(term list#term)list)):int64`;
    `read RAX s`;`word(pc+54):int64`] HT_CLAIMS_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "published")))
    (STRIP_ASSUME_TAC o MATCH_MP HT_PUBLISH_PROTECTED)) THEN
  FIRST_ASSUM (fun th -> ASSUME_TAC (SPECL [`stack:int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`]
     (MATCH_MP HT_T_CHANGE th))) THEN
  MP_TAC (SPEC_ALL HT_IC_FRAME) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ic_done] THEN
  REMOVE_THEN "published" MP_TAC THEN REMOVE_THEN "valid" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC
      [`s:x86state`;vsubst [ht_t_ctx,`ctx:int64`] `ht_t_writes stack ctx cells ends room limit`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:term list`;`p:term`] THEN
  ASM_REWRITE_TAC[ht_stash;LENGTH;GSYM WORD_ADD;GSYM ADD1] THEN
  MATCH_MP_TAC HT_STORE_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;mk_icomb(`ht_claim_changes`,ht_t_ctx)] THEN ASM_REWRITE_TAC[]);;
