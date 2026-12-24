(* The staged payload remains available to the S and T validators even when
   the projection pass extends its cache and traverses hypotheses. *)
needs "../outer-proof/inst_validate.ml";;

let ht_ic_saved = new_definition
 `ht_ic_saved pc pool layout base cap tys tms pending ps keep s <=>
    keep s /\ ht_linked pool layout tys tms s /\
    bytes_loaded s (word(pc+5422)) ht_sub_mc /\
    ht_i_pairs (FST layout) base cap pending ps s`;;

let HT_IC_SAVED_ENV = prove
 (`!pc stack layout classes code cells ends room limit base cap keep q rest tys tms pending ps pool s.
    ht_ic_env pc stack layout classes code cells ends room limit base cap
     (ht_ic_saved pc pool layout base cap tys tms pending ps keep) q rest tys tms s <=>
    ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
    ht_linked pool layout tys tms s /\ bytes_loaded s (word(pc+5422)) ht_sub_mc /\
    ht_i_pairs (FST layout) base cap pending ps s`,
  REWRITE_TAC[ht_ic_env;ht_ic_saved] THEN MESON_TAC[]);;

let HT_IC_PAIRS = prove
 (`!ctx pc base cap writes s t pending ps.
    ht_i_hold_clear ctx pc base cap writes /\ ht_protected writes s t /\
    bytes_loaded s (word(pc+5422)) ht_sub_mc /\ ht_i_pairs ctx base cap pending ps s
    ==> bytes_loaded t (word(pc+5422)) ht_sub_mc /\ ht_i_pairs ctx base cap pending ps t`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`ctx:int64`;`pc:num`;`base:int64`;`cap:num`;
      `writes:(int64#num)list`;`s:x86state`;`t:x86state`;
      `(word 0:int64,[]:byte list,[]:type list,[]:term list,[]:(term list#term)list,
         []:(num list)list,pending:ht_rule option)`;`ps:(num#num)list`] HT_I_KEEP) THEN
  REWRITE_TAC[ht_i_hold]);;

let HT_IC_SAVED_SETUP = prove
 (`!pc stack layout classes code cells ends room limit base cap keep q rest tys tms pending ps pool.
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_i_hold_clear (FST layout) pc base cap (ht_t_writes stack (FST layout) cells ends room limit) ==>
    ht_ic_setup pc stack layout classes code cells ends room limit
      (ht_ic_saved pc pool layout base cap tys tms pending ps keep) q rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ic_setup;ht_ic_saved] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_LINK_KEEP]; ASM_MESON_TAC[HT_IC_PAIRS]]);;

let ht_ic_shared = new_definition
 `ht_ic_shared pc stack layout classes code cells ends room limit base cap pool <=>
    let ctx = FST layout in
    let sp = word_sub stack (word 16) in
    ht_ic_place pc stack layout classes code cells ends room limit /\
    ht_link_clear pool layout (ht_t_writes stack ctx cells ends room limit) /\
    ht_i_hold_clear ctx pc base cap (ht_t_writes stack ctx cells ends room limit) /\
    ht_ready_place (pc+7007) sp layout pool cells ends room limit /\
    ht_ic_pass pc stack layout classes code cells ends room limit (ht_pc_writes sp pool) /\
    ht_i_hold_clear ctx pc base cap (ht_pc_writes sp pool) /\
    ht_ic_pass pc stack layout classes code cells ends room limit (ht_iv_writes sp base cap)`;;

let ht_ic_continue_spec =
 `!tail pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending ps xs pool.
    ht_ic_shared pc stack layout classes code cells ends room limit base cap pool /\
    ht_suite tail (pc+8038) (word_sub stack (word 16)) base cap layout pool cells ends room limit /\
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_iv_writes (word_sub stack (word 16)) base cap) /\
    (!u v. ht_protected (ht_pc_writes (word_sub stack (word 16)) pool) u v ==>
           keep u ==> keep v) /\
    (!u v. ht_protected (ht_iv_writes (word_sub stack (word 16)) base cap) u v ==>
           keep u ==> keep v) /\
    code = APPEND ht_ready_mc tail
    ==> ht_ic_continue pc stack layout classes code cells ends room limit base cap
          (ht_ic_saved pc pool layout base cap tys tms pending ps keep) q rest
          tys tms db ns pending ps xs
          (ht_ic_done pc stack layout classes code cells ends room limit base cap keep q rest
            tys tms db ns pending xs pool)`;;

let HT_IC_CONTINUE = prove
 (ht_ic_continue_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ic_shared;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_ic_continue;hoare;HT_IC_SAVED_ENV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o el 4 o CONJUNCTS o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env`)) THEN
  FIRST_ASSUM (ASSUME_TAC o el 8 o CONJUNCTS o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `code = APPEND ht_ready_mc tail`;
       bytes_loaded_append;HT_READY_LENGTH;GSYM WORD_ADD;ARITH_RULE `(pc+7007)+1031 = pc+8038`] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `code:byte list`)) THEN
  MP_TAC(SPECL [`ps:(num#num)list`;`pc+7007`;`word_sub stack (word 16):int64`;
     mk_var("layout",type_of ht_layout_tm);mk_var("pool",type_of ht_projection_tm);
     `tys:type list`;`tms:term list`;`word((pc+5990)+159):int64`;
     `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`db:(term list#term)list`;
     `ns:(num list)list`;`pending:ht_rule option`;`h:term list`;`p:term`] HT_READY_RUN_PAIRS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+5990)+1017=pc+7007`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "projected") STRIP_ASSUME_TAC) THEN
  let pool = mk_var("pool",type_of ht_projection_tm) in
  let writes = mk_icomb(mk_icomb(`ht_pc_writes`,`word_sub stack (word 16):int64`),pool) in
  MP_TAC(SPECL (ht_ic_args @ ht_ic_payload @ [`h:term list`;`p:term`;`s:x86state`;`t:x86state`;writes])
    HT_IC_PASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REMOVE_THEN "projected" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC (SPECL ht_ic_publish_args HT_IC_PUBLISH) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
    ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 =
                                 word_sub s (word 8)`];ALL_TAC] THEN
  MP_TAC(SPECL [ht_t_ctx;`pc:num`;`base:int64`;`cap:num`;writes;`s:x86state`;`t:x86state`;
     `pending:ht_rule option`;`ps:(num#num)list`] HT_IC_PAIRS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `code = APPEND ht_ready_mc tail`;
       bytes_loaded_append;HT_READY_LENGTH;GSYM WORD_ADD;ARITH_RULE `(pc+7007)+1031 = pc+8038`] o
    el 8 o CONJUNCTS o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env` && rand(concl th) = `t:x86state`)) THEN
  MP_TAC(SPEC_ALL HT_IC_VALIDATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `(pc+7007)+1031 = pc+8038`]) THEN ASM_REWRITE_TAC[]);;

let ht_ic_handler_spec =
 `!tail pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending ps a bs used pool.
    ht_ic_shared pc stack layout classes code cells ends room limit base cap pool /\
    ht_suite tail (pc+8038) (word_sub stack (word 16)) base cap layout pool cells ends room limit /\
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_pc_writes (word_sub stack (word 16)) pool) /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_iv_writes (word_sub stack (word 16)) base cap) /\
    (!u v. ht_protected (ht_pc_writes (word_sub stack (word 16)) pool) u v ==>
           keep u ==> keep v) /\
    (!u v. ht_protected (ht_iv_writes (word_sub stack (word 16)) base cap) u v ==>
           keep u ==> keep v) /\
    code = APPEND ht_ready_mc tail /\
    ht_t_span stack layout cells ends room limit a bs /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH db <= limit /\ used <= room
    ==> hoare x86
     (\s. read RIP s = word(pc+5990) /\ read RSP s = stack /\ read RDX s = word 116 /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\ ht_input s a bs /\
          ht_ic_env pc stack layout classes code cells ends room limit base cap
            (ht_ic_saved pc pool layout base cap tys tms pending ps keep) q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\ ht_archive cells ends used tms db s)
     (ht_ic_done pc stack layout classes code cells ends room limit base cap keep q rest
        tys tms db ns pending (MAP val bs) pool)`;;

let HT_IC_HANDLER = prove
 (ht_ic_handler_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `code = APPEND ht_ready_mc tail` SUBST_ALL_TAC THEN
  MATCH_MP_TAC HT_IC_HANDLER_WITH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_IC_SAVED_SETUP THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ic_shared;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_ic_shared`)) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPEC `tail:byte list` HT_IC_CONTINUE) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[HT_IC_SAVED_ENV] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_ic_done]]);;
