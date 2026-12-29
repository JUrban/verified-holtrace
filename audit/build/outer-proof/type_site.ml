(* Both substitution sites reserve the same memory. T also needs the
   type slot vector for its original and replacement operands. *)
needs "../outer-proof/inst_site.ml";;
needs "../outer-proof/tvalidator.ml";;

let ht_tv_space = new_definition
 `ht_tv_space pc stack p cap layout pool cells ends room limit <=>
    let writes = ht_iv_writes stack p cap in
    ht_space layout /\ cap <= 2 EXP 61 /\
    nonoverlapping (p,8*cap) (ht_sc_area stack 3145808) /\
    nonoverlapping (stack,8) (p,8*cap) /\
    ALL (nonoverlapping (word pc,LENGTH ht_trule_mc)) writes /\
    ALL (nonoverlapping (FST layout,312)) writes /\
    ALL (nonoverlapping (cells,8*room)) writes /\
    ALL (nonoverlapping (ends,8*(limit+1))) writes /\
    ht_link_clear pool layout writes /\
    ?lc lb tbl masks cache wire depth.
      pool = (word_add (FST layout) (word 216),lc,lb,tbl,masks,cache,wire,depth) /\
      ht_on_wire layout wire depth /\ lc < 2 EXP 31`;;

let HT_TV_PLACE = prove
 (`!pc stack p cap layout pool cells ends room limit count.
    ht_tv_space pc stack p cap layout pool cells ends room limit /\ 2*count <= cap ==>
    ht_ti_place pc stack p count`,
  REWRITE_TAC[ht_tv_space;LET_DEF;LET_END_DEF;ht_iv_writes;ht_ti_place;HT_TRULE_LENGTH;ht_sc_area;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_tv_view_spec =
 `!pc stack p cap layout pool cells ends room limit count s tys tms db i.
    ht_tv_space pc stack p cap layout pool cells ends room limit /\ 2*count <= cap /\
    bytes_loaded s (word pc) ht_trule_mc /\
    ht_linked pool layout tys tms s /\ ht_pc_filled (FST layout) s /\
    ht_proof_store (FST layout) cells ends room limit tms db s /\
    read (memory :> bytes64 (word_add (FST layout) (word 160))) s = word i /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word(LENGTH db - 1) /\
    read (memory :> bytes64 (word_add (FST layout) (word 288))) s = p ==>
    ht_ti_view pc stack (FST layout) tms tys db cells ends i p count s`;;

let HT_TV_VIEW = prove
 (ht_tv_view_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_ti_view] THEN
  CONJ_TAC THENL [MATCH_MP_TAC (SPEC_ALL HT_TV_PLACE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tv_space;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_tv_space`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_proof_store] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_proof_store`)) THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
     is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "pool")) THEN
  let writes = `ht_iv_writes stack p cap` in
  MP_TAC(SPECL [mk_var("layout",type_of ht_layout_tm);`lc:num`;`lb:int64`;`tbl:int64`;
    `masks:int64`;`cache:int64`;`wire:int64`;`depth:num`;`tys:type list`;`tms:term list`;
    `s:x86state`;writes] HT_TI_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`slots:int64`;`cache:int64`;`wire:int64`;`lb:int64`;`masks:int64`;
    `nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;`used:num`;
    `ws:int64 list`;`nb:int64`;`tb:int64`;`names:num->string->bool`;`ts:int64 list`;`ks:int64 list`;
    `lc:num`;`tbl:int64`;`tslots:int64`;`tws:int64 list`] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    ASSUME_TAC(MATCH_MP HT_IV_WITHIN (CONJ th h)))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_IV_HEADERS (CONJ th h)))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    let data = MATCH_MP th h in
    if fst(strip_comb(concl data)) = `ht_ti_data`
    then STRIP_ASSUME_TAC(REWRITE_RULE[ht_ti_data;ht_si_data] data) else failwith "data")) THEN
  MP_TAC(INST [writes,`writes:(int64#num)list`] (SPEC_ALL HT_IV_ARCHIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `used <= 2 EXP 61` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_ta_live] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN
  MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [writes;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_input;GSYM bytes_loaded]);;

let HT_TV_PENDING = prove
 (`!tys tms n i y ps r.
    ht_saved_rule tys tms n 84 i y ps r ==> ht_i_pending (SOME r)`,
  REWRITE_TAC[ht_saved_rule;ht_i_pending;ARITH_EQ] THEN MESON_TAC[]);;

let ht_tv_call_spec =
 `!pc stack p cap layout pool cells ends room limit ra tys tms db i y r ps h q.
    ht_tv_space pc stack p cap layout pool cells ends room limit /\
    ht_saved_rule tys tms (LENGTH db) 84 i y ps r /\ LENGTH db < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_trule_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = FST layout /\ read RBX s = FST layout /\
          ht_queued (FST layout) 84 i y s /\
          read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word (LENGTH db) /\
          ht_i_pairs (FST layout) p cap (SOME r) ps s /\
          ht_linked pool layout tys tms s /\ ht_pc_filled (FST layout) s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,q) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_set_step r db (h,q)))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_iv_writes stack p cap) s t)`;;

let HT_TV_CALL = prove
 (ht_tv_call_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TV_PENDING) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_i_pairs] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_i_pairs`)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_queued] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_queued`)) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;ht_t_ctx;`ra:int64`;`tms:term list`;`tys:type list`;
    `db:(term list#term)list`;`cells:int64`;`ends:int64`;`i:num`;`y:num`;`r:ht_rule`;
    `ps:(num#num)list`;`p:int64`;`h:term list`;`q:term`] HT_T_VALIDATOR) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tv_space;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_tv_space`)) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TV_VIEW THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;mk_var("pool",type_of ht_projection_tm);`room:num`;`limit:num`] THEN
    ASM_REWRITE_TAC[LENGTH;ARITH_RULE `SUC n - 1 = n`];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o REWRITE_RULE[ht_si_frame])) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_IV_WITHIN THEN EXISTS_TAC `LENGTH(ps:(num#num)list)` THEN ASM_REWRITE_TAC[]);;
