(* Fields that must survive each of the three phases of the t handler. *)
needs "../outer-proof/claim_place.ml";;

let ht_t_setup = new_definition
 `ht_t_setup pc stack layout classes code cells ends room limit keep q rest <=>
    ht_t_place pc stack layout classes code cells ends room limit /\
    ht_t_span stack layout cells ends room limit q rest /\
    (!u v. ht_protected (ht_t_writes stack (FST layout) cells ends room limit) u v ==>
           keep u ==> keep v)`;;

let ht_t_frame_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms s t.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
    ht_claim_regs s t /\ ht_protected (ht_t_writes stack (FST layout) cells ends room limit) s t
    ==> ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms t`;;

let HT_T_FRAME = prove
 (ht_t_frame_spec,
  REWRITE_TAC[ht_t_setup;ht_t_place] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPEC_ALL HT_T_KEEP) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_T_SPAN_CLEAR THEN ASM_REWRITE_TAC[]);;

let ht_t_finished = new_definition
 `ht_t_finished pc stack layout classes code cells ends room limit keep q rest
      tys tms db ns pending xs s <=>
    read RIP s = word(pc + 54) /\ read RSP s = word_add stack (word 8) /\
    ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\
     ?h p. ht_set_advance (CONS 116 xs) (tys,tms,db,ns,pending) =
             SOME(tys,tms,CONS (h,p) db,ns,NONE) /\
           ht_stash (FST layout) (tys,tms,CONS (h,p) db,ns,NONE) [] s /\
           ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)`;;

let ht_t_validate_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending xs ids h p.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    (!k. k < 256 ==> ht_validator code k) /\ LENGTH db < limit /\ ~(pending = NONE) /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. read RIP s = word((pc+5422)+1017) /\ read RDI s = FST layout /\ read RSI s = word 1 /\
          read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word((pc+5422)+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
      (ht_t_finished pc stack layout classes code cells ends room limit keep q rest
         tys tms db ns pending xs)`;;

let ht_t_ctx = mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm));;

let HT_T_VALIDATE = prove
 (ht_t_validate_spec,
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
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP HT_GOAL_VIEW (CONJ th h)))) THEN
  MP_TAC (SPECL [`pc+5422`;`stack:int64`;ht_t_ctx;`word(pc+54):int64`;
    `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`code:byte list`;`tys:type list`;
    `tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;`pending:ht_rule option`;
    `xs:num list`;`ids:num list`;`h:term list`;`p:term`] HT_VALIDATED_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+5422)+1017 = pc+6439`];ALL_TAC] THEN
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

(* The continuation owns the entire transition from the validator
   entry. It may use additional storage and fail without restoring it. *)
let ht_t_continue = new_definition
 `ht_t_continue pc stack layout classes code cells ends room limit keep q rest
      tys tms db ns pending xs out <=>
    !ids h p.
      LENGTH db < limit /\ ~(pending = NONE) /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. read RIP s = word((pc+5422)+1017) /\ read RDI s = FST layout /\ read RSI s = word 1 /\
          read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word((pc+5422)+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
      out`;;

let ht_t_stage_spec =
 `!pc stack layout classes code cells ends room limit keep q rest tys tms db ns pending xs ids h p used out.
    ht_t_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_t_continue pc stack layout classes code cells ends room limit keep q rest
      tys tms db ns pending xs out /\
    LENGTH db < limit /\ ~(pending = NONE) /\ used + LENGTH ids <= room /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. read RIP s = word((pc+5422)+123) /\ read RSP s = stack /\
          read RCX s = word used /\ read RAX s = word(LENGTH ids) /\
          ht_t_env pc stack layout classes code cells ends room limit keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) [] s /\
          ht_archive cells ends used tms db s /\ ht_interval cells used ids s)
      out`;;

let ht_t_places = [`pc:num`;`stack:int64`;mk_var("layout",type_of ht_layout_tm);
     `classes:int64`;`code:byte list`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`];;

let ht_t_open_tac =
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_t_setup] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_setup`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_place`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_stash] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_stash`));;

let HT_T_STAGE = prove
 (ht_t_stage_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_t_open_tac THEN
  let n = `LENGTH (db:(term list#term)list)` in
  MP_TAC (SPECL (ht_t_places @ [n;`used:num`]) HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
  MP_TAC (SPECL (ht_t_places @ [n]) HT_T_READY_SPACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> HT_CHAIN_TAC (MATCH_MP
    (SPECL [`pc+5422`;`stack:int64`;ht_t_ctx;`ends:int64`;n;`used:num`;`LENGTH (ids:num list)`]
      HT_READY_CALL) th)) THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+5422)+632 = pc+6054`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_T_FRAME) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_READY THEN EXISTS_TAC n THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN (vsubst [ht_t_ctx,`ctx:int64`]
    `ht_stash ctx (tys,tms,db,ns,pending) [] t`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_STASH_MEMORY THEN MAP_EVERY EXISTS_TAC
     [`ht_ready_writes stack ends (LENGTH (db:(term list#term)list))`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`stack:int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;`used:num`;
      `tms:term list`;`db:(term list#term)list`;`s:x86state`;`t:x86state`;`ids:num list`;
      `h:term list,p:term`] HT_READY_ARCHIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPECL [`ids:num list`;`h:term list`;`p:term`] o
    REWRITE_RULE[ht_t_continue] o check (fun th -> fst(strip_comb(concl th)) = `ht_t_continue`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
  ASM_REWRITE_TAC[ht_proof_store;LENGTH] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_env` && rand(concl th) = `t:x86state`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_buffers] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_claim_buffers`)) THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC n <= m <=> n < m`] THEN
  EXISTS_TAC `used + LENGTH (ids:num list)` THEN ASM_REWRITE_TAC[]);;
