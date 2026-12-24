(* Check T first and otherwise run the nine-rule validator unchanged. *)
needs "../outer-proof/type_site.ml";;
needs "../outer-proof/inst_guard.ml";;

let ht_guardtypeinst_mc = define_assert_from_elf "ht_guardtypeinst_mc" "../guardtypeinst.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x54;0x0f;0x85;0x76;0x04;
   0x00;0x00]);;

let HT_GUARDTYPEINST_EXEC = X86_MK_EXEC_RULE ht_guardtypeinst_mc;;


let HT_TYPE_GUARD = prove
 (`ht_guard ht_guardtypeinst_mc 84 1142`,ht_guard_tac HT_GUARDTYPEINST_EXEC 84);;

let ht_ten_tail = new_definition
 `ht_ten_tail = APPEND ht_guardtypeinst_mc (APPEND ht_trule_mc ht_nine_tail)`;;

let ht_ten_space = new_definition
 `ht_ten_space pc stack p cap layout pool cells ends room limit <=>
    ht_tv_space (pc+14) stack p cap layout pool cells ends room limit /\
    ht_iv_space (pc+1170) stack p cap layout pool cells ends room limit`;;

let ht_tv_ten_spec =
 `!pc stack p cap layout pool cells ends room limit ra tys tms db k i y r ps h q.
    ht_ten_space pc stack p cap layout pool cells ends room limit /\
    k < 256 /\ (k = 83 \/ k = 84 \/ ps = []) /\
    ht_saved_rule tys tms (LENGTH db) k i y ps r /\ ht_permitted db (SOME r) /\
    LENGTH db < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ten_tail /\ read RIP s = word pc /\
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

let HT_TV_TEN = prove
 (ht_tv_ten_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN
  REWRITE_TAC[ht_ten_space] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pairs") STRIP_ASSUME_TAC))) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_queued] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_queued`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ten_tail;bytes_loaded_append;
      GSYM WORD_ADD;fst HT_GUARDTYPEINST_EXEC;HT_TRULE_LENGTH;
      GSYM ADD_ASSOC;ARITH_RULE `14+1142=1156`] o
    check (fun th -> is_comb(concl th) && rand(concl th) = `ht_ten_tail`)) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;ht_t_ctx;`word k:int64`] (REWRITE_RULE[ht_guard;
    fst HT_GUARDTYPEINST_EXEC;ARITH_RULE `14+1142=1156`] HT_TYPE_GUARD)) THENL
    [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_branch] o MATCH_MP HT_AT_BRANCH)) THEN
  SUBGOAL_THEN `(word k:int64 = word 84) <=> k = 84` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  let args = [`stack:int64`;`p:int64`;`cap:num`;mk_var("layout",type_of ht_layout_tm);
     mk_var("pool",type_of ht_projection_tm);`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
     `ra:int64`;`tys:type list`;`tms:term list`;`db:(term list#term)list`] in
  let rest = [`i:num`;`y:num`;`r:ht_rule`;`ps:(num#num)list`;`h:term list`;`q:term`] in
  ASM_CASES_TAC `k = 84` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [UNDISCH_THEN `k = 84` SUBST_ALL_TAC THEN
    MP_TAC(SPECL ([`pc+14`] @ args @ rest) HT_TV_CALL);
    MP_TAC(SPECL ([`pc+1156`] @ args @ [`k:num`] @ rest) HT_IV_NINE)] THEN
  (ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ADD_ASSOC;ARITH_RULE `1156+14=1170`];
    DISCH_THEN HT_CHAIN_TAC] THENL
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
      ASM_MESON_TAC[]]]));;
