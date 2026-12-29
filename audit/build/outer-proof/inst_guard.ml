(* The S guard skips exactly the 810-byte term-substitution validator.
   The remaining instructions still reject every T claim. *)
needs "../outer-proof/inst_site.ml";;
needs "../outer-proof/eight_code.ml";;

let ht_guardinst_mc = define_assert_from_elf "ht_guardinst_mc" "../guardinst.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x53;0x0f;0x85;0x2a;0x03;
   0x00;0x00]);;

let HT_GUARDINST_EXEC = X86_MK_EXEC_RULE ht_guardinst_mc;;

let HT_INST_GUARD = prove
 (`ht_guard ht_guardinst_mc 83 810`,ht_guard_tac HT_GUARDINST_EXEC 83);;

let ht_nine_tail = new_definition
 `ht_nine_tail = APPEND (APPEND ht_guardinst_mc ht_srule_mc) ht_eight_tail`;;

let HT_NINE_SKIP = prove
 (`!k. k < 256 /\ ~(k = 83) ==> ht_permitted_validator ht_nine_tail k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_nine_tail] THEN
  MATCH_MP_TAC HT_PERMITTED_SKIP THEN ASM_SIMP_TAC[HT_EIGHT_TAIL] THEN
  MATCH_MP_TAC HT_GUARD_SKIP THEN MAP_EVERY EXISTS_TAC [`83`;`810`] THEN
  REWRITE_TAC[HT_INST_GUARD;HT_SRULE_LENGTH;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let HT_IV_OTHER = prove
 (`!tys tms db k i y ps r.
    ~(k = 83) /\ (k = 83 \/ k = 84 \/ ps = []) /\
    ht_saved_rule tys tms (LENGTH db) k i y ps r /\ ht_permitted db (SOME r) ==>
    ?v. ht_saved_rule tys tms (LENGTH db) k i y [] v /\ ht_permitted db (SOME v) /\
        (!h p. ht_direct v db h p ==> ht_set_step r db (h,p))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `k = 84` THENL
   [ASM_REWRITE_TAC[ht_saved_rule;ARITH_EQ] THEN STRIP_TAC THEN
    EXISTS_TAC `HType i' []` THEN REWRITE_TAC[ht_direct;ht_permitted;option_INJ;distinctness "ht_rule"] THEN
    ASM_MESON_TAC[ht_pair_slots;ALL2];
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `r:ht_rule` THEN
    ASM_MESON_TAC[HT_DIRECT]]);;

let HT_IV_LINK = prove
 (`!pool layout us vs s t.
    read memory t = read memory s /\ ht_linked pool layout us vs s ==>
    ht_linked pool layout us vs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_LINK_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`[]:(int64#num)list`] THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE;ht_link_clear;ALLPAIRS] THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v))
    [mk_var("layout",type_of ht_layout_tm);mk_var("pool",type_of ht_projection_tm)] THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear;ht_projection_regions;
    ht_name_regions;ht_type_regions;ht_term_regions;ALLPAIRS;ALL]);;

let ht_iv_nine_spec =
 `!pc stack p cap layout pool cells ends room limit ra tys tms db k i y r ps h q.
    ht_iv_space (pc+14) stack p cap layout pool cells ends room limit /\
    k < 256 /\ (k = 83 \/ k = 84 \/ ps = []) /\
    ht_saved_rule tys tms (LENGTH db) k i y ps r /\ ht_permitted db (SOME r) /\
    LENGTH db < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_nine_tail /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = FST layout /\ read RSI s = word 1 /\ read RBX s = FST layout /\
          ht_queued (FST layout) k i y s /\
          read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word (LENGTH db) /\
          ht_i_pairs (FST layout) p cap (SOME r) ps s /\
          ht_linked pool layout tys tms s /\ ht_pc_filled (FST layout) s /\
          ht_indexed_view (FST layout) tms s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,q) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_set_step r db (h,q)))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_iv_writes stack p cap) s t)`;;

let HT_IV_NINE = prove
 (ht_iv_nine_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pairs") STRIP_ASSUME_TAC))) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ASM_CASES_TAC `k = 83` THENL
   [UNDISCH_THEN `k = 83` SUBST_ALL_TAC;
    MP_TAC(SPEC_ALL HT_IV_OTHER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `v:ht_rule` STRIP_ASSUME_TAC)] THEN
    MP_TAC(SPEC `k:num` HT_NINE_SKIP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`pc:num`;`stack:int64`;ht_t_ctx;`ra:int64`;`cells:int64`;
       `ends:int64`;`room:num`;`limit:num`;`tys:type list`;`tms:term list`;
       `db:(term list#term)list`;`i:num`;`y:num`;`v:ht_rule`;`h:term list`;`q:term`] o
       REWRITE_RULE[ht_permitted_validator]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status"))) STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[]] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_queued] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_queued`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_nine_tail;bytes_loaded_append;
      GSYM WORD_ADD;fst HT_GUARDINST_EXEC] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `ht_nine_tail`)) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;ht_t_ctx] (REWRITE_RULE[ht_skip_validator;fst HT_GUARDINST_EXEC]
      (MATCH_MP HT_GUARD_ENTER HT_INST_GUARD))) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  MP_TAC(SPECL [`pc+14`;`stack:int64`;`p:int64`;`cap:num`;mk_var("layout",type_of ht_layout_tm);
     mk_var("pool",type_of ht_projection_tm);`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
     `ra:int64`;`tys:type list`;`tms:term list`;`db:(term list#term)list`;`i:num`;`y:num`;
     `r:ht_rule`;`ps:(num#num)list`;`h:term list`;`q:term`] HT_IV_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC (SPECL [ht_t_ctx;`tms:term list`;`CONS (h,q) (db:(term list#term)list)`;
      `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`s:x86state`;`u:x86state`]
      HT_CACHED_MEMORY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
      ASSUME_TAC(MATCH_MP HT_IV_LINK (CONJ th h)))) THEN
    (let defs = [ht_queued;ht_pc_filled;ht_i_pairs;ht_arena;bytes_loaded;READ_COMPONENT_COMPOSE] in
    RULE_ASSUM_TAC (REWRITE_RULE defs) THEN ASM_REWRITE_TAC defs);
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE])) THEN
    MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
      ASM_MESON_TAC[]]]);;
