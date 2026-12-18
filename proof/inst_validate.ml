(* The read-only fixed rules and the S rule both justify the same
   set-based logical transition. No opcode-specific premise remains. *)
needs "../../proof/inst_guard.ml";;

let HT_IV_CLAIM = prove
 (`!tys tms db ns r xs ids h p.
     ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p) /\
     ht_set_step r db (h,p) ==>
     ht_set_advance (CONS 116 xs) (tys,tms,db,ns,SOME r) =
         SOME(tys,tms,CONS (h,p) db,ns,NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_set_advance;ht_kind;HD;ARITH_EQ;ht_bind] THEN
  STRIP_TAC THEN SUBGOAL_THEN `ht_read_claim tms (CONS 116 xs) = SOME(h,p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_IDS_CLAIM];ASM_REWRITE_TAC[ht_bind]]);;

let ht_iv_validate_spec =
 `!pc stack base cap layout pool cells ends room limit ra tys tms db ns pending ps xs ids h p.
    ht_iv_space (pc+14) stack base cap layout pool cells ends room limit /\
    ~(pending = NONE) /\ ht_permitted db pending /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_nine_tail /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = FST layout /\ read RSI s = word 1 /\ read RBX s = FST layout /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\
          ht_i_pairs (FST layout) base cap pending ps s /\
          ht_linked pool layout tys tms s /\ ht_pc_filled (FST layout) s /\
          ht_indexed_view (FST layout) tms s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_set_advance (CONS 116 xs) (tys,tms,db,ns,pending) =
              SOME(tys,tms,CONS (h,p) db,ns,NONE)))
     (\s t. ht_claim_regs s t /\ ht_protected (ht_iv_writes stack base cap) s t)`;;

let HT_IV_VALIDATE = prove
 (ht_iv_validate_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_stash] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_stash`)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `y:num`
       (X_CHOOSE_THEN `r:ht_rule` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`base:int64`;`cap:num`;mk_var("layout",type_of ht_layout_tm);
     mk_var("pool",type_of ht_projection_tm);`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
     `ra:int64`;`tys:type list`;`tms:term list`;`db:(term list#term)list`;`k:num`;`i:num`;`y:num`;
     `r:ht_rule`;`ps:(num#num)list`;`h:term list`;`p:term`] HT_IV_NINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_IV_CLAIM THEN EXISTS_TAC `ids:num list` THEN ASM_REWRITE_TAC[]);;

let ht_ic_pass = new_definition
 `ht_ic_pass pc stack layout classes code cells ends room limit writes <=>
    ht_ic_safe pc stack layout classes code writes /\
    ALL (\r. ALL (nonoverlapping r) writes) (ht_proof_regions (FST layout) cells ends room limit) /\
    ALL (nonoverlapping (word_add (FST layout) (word 152),32)) writes /\
    ALL (nonoverlapping (word_sub stack (word 16),16)) writes`;;

let ht_ic_pass_spec =
 `!pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending ps h p s t writes.
    ht_ic_pass pc stack layout classes code cells ends room limit writes /\
    ALL (nonoverlapping (q,LENGTH rest)) writes /\
    (!u v. ht_protected writes u v ==> keep u ==> keep v) /\
    ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
    ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\
    ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s /\
    ht_claim_regs s t /\ ht_protected writes s t
    ==> ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms t /\
        ht_stash (FST layout) (tys,tms,db,ns,pending) ps t /\
        ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) t /\
        read (memory :> bytes64 (word_sub stack (word 16))) t =
          read (memory :> bytes64 (word_sub stack (word 16))) s /\
        read (memory :> bytes64 (word_sub stack (word 8))) t =
          read (memory :> bytes64 (word_sub stack (word 8))) s`;;

let HT_IC_PASS = prove
 (ht_ic_pass_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ic_pass] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC (SPEC_ALL HT_IC_KEEP) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_STASH_MEMORY;
    CONJ_TAC THENL [MATCH_MP_TAC HT_STORE_KEEP;MATCH_MP_TAC HT_PASS_STACK]] THEN
  REPEAT(W(fun (_,w) ->
    let v,_ = dest_exists w in
    EXISTS_TAC (if type_of v = `:x86state` then `s:x86state` else `writes:(int64#num)list`))) THEN
  ASM_REWRITE_TAC[]);;

let ht_ic_validate_spec =
 `!pc stack layout classes code cells ends room limit base cap keep q rest tys tms db ns pending ps xs pool h p ids.
    ht_ic_setup pc stack layout classes code cells ends room limit keep q rest /\
    ht_link_clear pool layout (ht_t_writes stack (FST layout) cells ends room limit) /\
    ht_iv_space ((pc+8038)+14) (word_sub stack (word 16)) base cap layout pool cells ends room limit /\
    ht_ic_pass pc stack layout classes code cells ends room limit
      (ht_iv_writes (word_sub stack (word 16)) base cap) /\
    ALL (nonoverlapping (q,LENGTH rest)) (ht_iv_writes (word_sub stack (word 16)) base cap) /\
    (!u v. ht_protected (ht_iv_writes (word_sub stack (word 16)) base cap) u v ==>
           keep u ==> keep v) /\
    LENGTH db < limit /\ ~(pending = NONE) /\ ht_permitted db pending /\
    ht_slot_list (LENGTH tms) xs = SOME ids /\ ht_sequent_ids tms ids (h,p)
    ==> hoare x86
     (\s. bytes_loaded s (word(pc+8038)) ht_nine_tail /\
          read RIP s = word(pc+8038) /\ read RDI s = FST layout /\ read RSI s = word 1 /\
          read RSP s = word_sub stack (word 16) /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word((pc+5990)+159) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH db) /\
          ht_ic_env pc stack layout classes code cells ends room limit base cap keep q rest tys tms s /\
          ht_stash (FST layout) (tys,tms,db,ns,pending) ps s /\
          ht_i_pairs (FST layout) base cap pending ps s /\
          ht_linked pool layout tys tms s /\ ht_pc_filled (FST layout) s /\
          ht_indexed_view (FST layout) tms s /\
          ht_proof_store (FST layout) cells ends room limit tms (CONS (h,p) db) s)
     (ht_ic_done pc stack layout classes code cells ends room limit base cap keep q rest
         tys tms db ns pending xs pool)`;;

let ht_ic_publish_args = ht_ic_args @ ht_t_payload @
  [`xs:num list`;mk_var("pool",type_of ht_projection_tm);`h:term list`;`p:term`];;

let HT_IC_VALIDATE = prove
 (ht_ic_validate_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_ic_env] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ic_env`)) THEN
  let lay = mk_var("layout",type_of ht_layout_tm) and pool = mk_var("pool",type_of ht_projection_tm) in
  MP_TAC(SPECL [`pc+8038`;`word_sub stack (word 16):int64`;`base:int64`;`cap:num`;lay;pool;
     `cells:int64`;`ends:int64`;`room:num`;`limit:num`;`word((pc+5990)+159):int64`;
     `tys:type list`;`tms:term list`;`db:(term list#term)list`;`ns:(num list)list`;
     `pending:ht_rule option`;`ps:(num#num)list`;`xs:num list`;`ids:num list`;
     `h:term list`;`p:term`] HT_IV_VALIDATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "valid"))) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL (ht_ic_args @ ht_ic_payload @ [`h:term list`;`p:term`;`s:x86state`;`t:x86state`;
      `ht_iv_writes (word_sub stack (word 16)) base cap`]) HT_IC_PASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL ht_ic_publish_args HT_IC_PUBLISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state` o REWRITE_RULE[hoare])] THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 16)) (word 8):int64 =
                                 word_sub s (word 8)`] THEN
  SUBGOAL_THEN (list_mk_comb(`ht_linked`,[pool;lay;`tys:type list`;`tms:term list`;`t:x86state`]))
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC HT_LINK_KEEP THEN MAP_EVERY EXISTS_TAC
    [`s:x86state`;`ht_iv_writes (word_sub stack (word 16)) base cap`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_iv_space;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_iv_space`)) THEN ASM_REWRITE_TAC[]);;
