(* The free-variable traversal runs before projection. Both phases
   share the same scratch area. It remains disjoint from persistent data. *)
needs "../outer-proof/free_run.ml";;

let ht_ready_mc = new_definition
 `ht_ready_mc = APPEND ht_free_mc ht_precache_mc`;;

let HT_READY_LENGTH = prove
 (`LENGTH ht_ready_mc = 1031`,
  REWRITE_TAC[ht_ready_mc;LENGTH_APPEND;HT_FREE_LENGTH;fst HT_PRECACHE_EXEC] THEN ARITH_TAC);;

let ht_ready_place = new_definition
 `ht_ready_place pc stack layout pool cells ends room limit <=>
    ht_pc_place (pc+241) stack layout pool /\
    ht_link_clear pool layout [(ht_visit_area stack,3145728)] /\
    nonoverlapping (word(pc+101),140) (ht_visit_area stack,3145728) /\
    nonoverlapping (word(pc+241),790) (ht_visit_area stack,3145728) /\
    nonoverlapping (cells,8*room) (ht_visit_area stack,3145728) /\
    nonoverlapping (ends,8*(limit+1)) (ht_visit_area stack,3145728)`;;

let HT_VISIT_WRITES = prove
 (`!stack pool s t. ht_visit_post stack s t ==>
    ht_protected (ht_pc_writes stack pool) s t`,
  REWRITE_TAC[ht_visit_post;ht_visit_area;ht_pc_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_READY_KEEP = prove
 (`!stack pool s t u. ht_visit_post stack s t /\ ht_claim_regs t u /\
    ht_protected (ht_pc_writes stack pool) t u ==>
    ht_claim_regs s u /\ ht_protected (ht_pc_writes stack pool) s u`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_visit_post] th)) THEN
    ASSUME_TAC(SPEC `pool:(int64#num#int64#int64#int64#int64#int64#num)`
      (MATCH_MP HT_VISIT_WRITES th))) STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs;ht_protected]) THEN
  ASM_REWRITE_TAC[ht_claim_regs;ht_protected] THEN ASM_MESON_TAC[]);;

let ht_ready_pairs_spec =
 `!ps pc stack layout pool us vs ra cells ends room limit db ns pending h p.
    ht_ready_place pc stack layout pool cells ends room limit /\ ~(pending = NONE) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ready_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = FST layout /\ ht_linked pool layout us vs s /\
          ht_decls layout us vs s /\
          ht_stash (FST layout) (us,vs,db,ns,pending) ps s /\
          ht_proof_store (FST layout) cells ends room limit vs (CONS (h,p) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+1031) /\ read RSP s = stack /\
          read RDI s = FST layout /\ read RSI s = word 1 /\
          ht_linked pool layout us vs s /\ ht_indexed_view (FST layout) vs s /\
          ht_permitted db pending /\ ht_pc_filled (FST layout) s)
     (\s t. ht_claim_regs s t /\ ht_protected (ht_pc_writes stack pool) s t)`;;

let HT_READY_RUN_PAIRS = prove
 (ht_ready_pairs_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_ready_place;ht_ready_mc;
     bytes_loaded_append;GSYM WORD_ADD;HT_FREE_LENGTH] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let lay = mk_var("layout",type_of ht_layout_tm) and pool = mk_var("pool",type_of ht_projection_tm) in
  MP_TAC(SPECL [`ps:(num#num)list`;`pc:num`;`stack:int64`;ht_t_ctx;`ra:int64`;`cells:int64`;`ends:int64`;
    `room:num`;`limit:num`;`us:type list`;`vs:term list`;`db:(term list#term)list`;
    `ns:(num list)list`;`pending:ht_rule option`;`h:term list`;`p:term`] HT_FREE_RUN_PAIRS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VISIT_VIEW THEN EXISTS_TAC `us:type list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_pc_place;ht_link_clear];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN STRIP_ASSUME_TAC) ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (ASSUME_TAC o SPEC pool o MATCH_MP HT_VISIT_WRITES) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_visit_post];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_VISIT_RA) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o REWRITE_RULE[ht_visit_post] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_visit_post`)) THEN
  MP_TAC(SPECL [`pc+241`;`stack:int64`;lay;pool;`us:type list`;`vs:term list`;`ra:int64`] HT_PC_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
      MAP_EVERY EXISTS_TAC [`[(ht_visit_area stack,3145728)]`;`s:x86state`] THEN
      ASM_REWRITE_TAC[ALL;fst HT_PRECACHE_EXEC;ht_input;GSYM bytes_loaded];
      MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC
       [`s:x86state`;`[(ht_visit_area stack,3145728)]`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "status" o REWRITE_RULE[ARITH_RULE `(pc+241)+790=pc+1031`]) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];MATCH_MP_TAC HT_READY_KEEP THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_READY_RUN = SPEC `[]:(num#num)list` HT_READY_RUN_PAIRS;;
