(* Reading the t record and staging the private candidate do not need
   to inspect the pending operand pairs. *)
needs "../outer-proof/inst_env.ml";;
needs "../outer-proof/claim_handler.ml";;

let ht_ic_continue = new_definition
 `ht_ic_continue pc stack layout classes code cells ends room limit base cap keep q rest
      tys tms db ns pending ps xs out <=>
    !ids h p.
      LENGTH db < limit /\ ~(pending = NONE) /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. read RIP s = word((pc+5990)+1017) /\ read RDI s = FST layout /\ read RSI s = word 1 /\
          read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word((pc+5990)+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
      out`;;

let ht_ic_stage_spec =
 `!pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending ps xs ids h p used out.
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_ic_continue pc stack layout classes code cells ends room limit base cap keep q rest
      tys tms db ns pending ps xs out /\
    LENGTH db < limit /\ ~(pending = NONE) /\ used + LENGTH ids <= room /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. read RIP s = word((pc+5990)+123) /\ read RSP s = stack /\
          read RCX s = word used /\ read RAX s = word(LENGTH ids) /\
          ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\
          ht_archive cells ends used tms db s /\ ht_interval cells used ids s)
      out`;;


let ht_ic_places = [`pc:num`;`stack:int64`;mk_var("layout",type_of ht_layout_tm);
     `classes:int64`;`code:byte list`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`];;
let ht_ic_nominal = `pc+568`::tl ht_ic_places;;
let ht_ic_args = ht_ic_places @ [`base:int64`;`cap:num`];;
let ht_ic_payload = ht_t_payload @ [`ps:(num#num)list`];;

let ht_ic_open_tac =
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ic_setup] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_setup`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ic_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_place`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_t_place] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_t_place`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_stash] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_stash`));;

let HT_IC_STAGE = prove
 (ht_ic_stage_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_ic_open_tac THEN
  let n = `LENGTH (db:(term list#term)list)` in
  MP_TAC (SPECL (ht_ic_nominal @ [n;`used:num`]) HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
  MP_TAC (SPECL (ht_ic_nominal @ [n]) HT_T_READY_SPACE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(pc+568)+5422 = pc+5990`] THEN DISCH_THEN(fun th -> HT_CHAIN_TAC (MATCH_MP
    (SPECL [`pc+5990`;`stack:int64`;ht_t_ctx;`ends:int64`;n;`used:num`;`LENGTH (ids:num list)`]
      HT_READY_CALL) th)) THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+5990)+632 = pc+6622`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPEC_ALL HT_IC_FRAME) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_READY THEN EXISTS_TAC n THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN (vsubst [ht_t_ctx,`ctx:int64`]
    `ht_stash ctx (tys,tms,db,ns,pending) ps t`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_STASH_MEMORY THEN MAP_EVERY EXISTS_TAC
     [`ht_ready_writes stack ends (LENGTH (db:(term list#term)list))`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC (SPECL [`stack:int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;`used:num`;
      `tms:term list`;`db:(term list#term)list`;`s:x86state`;`t:x86state`;`ids:num list`;
      `h:term list,p:term`] HT_READY_ARCHIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (MP_TAC o SPECL [`ids:num list`;`h:term list`;`p:term`] o
    REWRITE_RULE[ht_ic_continue] o check (fun th -> fst(strip_comb(concl th)) = `ht_ic_continue`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
  ASM_REWRITE_TAC[ht_proof_store;LENGTH] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env` && rand(concl th) = `t:x86state`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_buffers] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_claim_buffers`)) THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC n <= m <=> n < m`] THEN
  EXISTS_TAC `used + LENGTH (ids:num list)` THEN ASM_REWRITE_TAC[]);;

let ht_ic_handler_with_spec =
 `!pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending ps a bs used out.
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_ic_continue pc stack layout classes code cells ends room limit base cap keep q rest
      tys tms db ns pending ps (MAP val bs) out /\
    (!s. read RIP s = word(pc+54) /\ read RSP s = word_add stack (word 8) /\
         read RAX s = word 0 /\
         ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s ==> out s) /\
    ht_t_span stack layout cells ends room limit a bs /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH db <= limit /\ used <= room
    ==> hoare x86
     (\s. read RIP s = word(pc+5990) /\ read RSP s = stack /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs /\
          ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\ ht_archive cells ends used tms db s)
      out`;;

let HT_IC_HANDLER_WITH = prove
 (ht_ic_handler_with_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_ic_open_tac THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(MATCH_MP HT_TERM_COUNT (CONJ th h)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_buffers] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_claim_buffers`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_i_fixed] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_i_fixed`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_static] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_static`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_archive] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_archive`)) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  let n = `LENGTH (db:(term list#term)list)` in
  let pend = vsubst [ht_t_ctx,`ctx:int64`] `read (memory :> bytes64 (word_add ctx (word 152))) s` in
  MP_TAC (SPECL [`bs:byte list`;`a:int64`;`classes:int64`;`tms:term list`;
    `cells:int64`;`ends:int64`;`used:num`;`room:num`;n;`limit:num`;pend;`pc+5990`;
    `stack:int64`;ht_t_ctx] HT_CLAIM_READ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL (ht_ic_nominal @ [`used:num`;`a:int64`;`bs:byte list`]) HT_T_PARSE_SPACE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(pc+568)+5422 = pc+5990`] THEN SIMP_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "parse")))
    STRIP_ASSUME_TAC) THEN
  MP_TAC (SPEC_ALL HT_IC_FRAME) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_T_PARSE THEN EXISTS_TAC `used:num` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REMOVE_THEN "parse" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPECL [`pc+5990`;`stack:int64`;`word(pc+54):int64`] HT_CLAIMS_REJECT) THENL
     [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_env] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env` && rand(concl th) = `t:x86state`)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_ASSUME_REJECT_FRAME)) THEN
      MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_IC_FRAME THEN
      EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]];
    ALL_TAC] THEN
  MP_TAC (SPECL (ht_ic_nominal @ [`LENGTH (db:(term list#term)list)`;`used:num`]) HT_T_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC (SPECL (ht_ic_args @ ht_ic_payload @
          [`MAP val (bs:byte list)`;`ids:num list`;`h:term list`;`p:term`;`used:num`;`out:x86state->bool`]) HT_IC_STAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_STASH_MEMORY THEN MAP_EVERY EXISTS_TAC
      [`ht_parse_writes stack (word_add cells (word(8*used))) (room-used)`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPEC_ALL HT_PARSE_ARCHIVE) THEN ASM_REWRITE_TAC[]]);;
