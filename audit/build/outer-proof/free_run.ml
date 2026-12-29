(* The precheck reads the actual parent of an ABS instruction and no
   later theorem. The pending fields are interpreted by ht_saved_rule. *)
needs "../outer-proof/visit_range.ml";;

let HT_ABSOPEN_KEEP = prove
 (`!s t. ht_absopen_frame s t ==> read memory t = read memory s /\
     ht_claim_regs s t /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_absopen_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_VISIT_READY = prove
 (`!pc work base slots nodes b v cells u h s t.
     ht_visit_ready pc work base slots nodes b v cells u h s /\ read memory t = read memory s
     ==> ht_visit_ready pc work base slots nodes b v cells u h t`,
  REWRITE_TAC[ht_visit_ready;ht_visit_site;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;

let ht_free_abs_spec =
 `!pc stack ctx ra cells ends room limit tms db i j v h p.
    nonoverlapping (word(pc+101),140) (ht_visit_area stack,3145728) /\
    nonoverlapping (cells,8*room) (ht_visit_area stack,3145728) /\
    nonoverlapping (ends,8*(limit+1)) (ht_visit_area stack,3145728) /\
    ht_slot tms i v /\ ht_slot db j (h,p) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_free_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RDI s = ctx /\
          ht_queued ctx 70 i j s /\ ht_visit_view ctx tms (ht_visit_area stack) s /\
          ht_proof_store ctx cells ends room limit tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+241) /\ read RSP s = stack /\ read RDI s = ctx /\
          ALL (\t. ~ht_occurs t v) (ht_local_list h))
     (ht_visit_post stack)`;;

let HT_FREE_ABS = prove
 (ht_free_abs_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_free_mc;bytes_loaded_append;
    GSYM WORD_ADD;fst HT_ABSOPEN_EXEC;ht_queued] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`pc+101`,`pc:num`;`ht_visit_area stack`,`work:int64`] (SPEC_ALL HT_VISIT_PREPARE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`slots:int64`;
    `base:int64`;`cells:int64`;`ends:int64`;`i:num`;`j:num`;`u:num`;`u+LENGTH (h:term list)`;
    `b:int64`;`k:int64`] HT_ABSOPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_boundary]) THEN ASM_REWRITE_TAC[ht_cell;GSYM ADD_ASSOC];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "status")
      (STRIP_ASSUME_TAC o MATCH_MP HT_ABSOPEN_KEEP)) THEN
  SUBGOAL_THEN `ht_visit_post stack s t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VISIT_BEFORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "status" MP_TAC THEN COND_CASES_TAC THENL
   [STRIP_TAC;STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM (fun ready -> FIRST_ASSUM (fun eq ->
    STRIP_ASSUME_TAC (REWRITE_RULE[ht_visit_ready] (MATCH_MP HT_VISIT_READY (CONJ ready eq))))) THEN
  MP_TAC(SPECL [`pc+101`;`stack:int64`;`ctx:int64`;`ra:int64`;`base:int64`;`nodes:num->term->bool`;
      `word_ushr (b:int64) 32`;`v:term`;`slots:int64`;`ht_cell cells u`;
      `ht_cell cells (u+LENGTH(h:term list))`;`h:term list`] HT_VISIT_RUN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM(fun key -> FIRST_ASSUM(fun tag ->
      MP_TAC(MATCH_MP HT_KEY_VAR (CONJ key tag)))) THEN MESON_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (ASSUME_TAC o REWRITE_RULE[ARITH_RULE `(pc+101)+140=pc+241`]) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_permitted = new_definition
 `ht_permitted db pending <=>
    !v j h p. pending = SOME (HAbs v j) /\ ht_get db j h p ==>
             ALL (\t. ~ht_occurs t v) (ht_local_list h)`;;

let HT_FREE_OTHER = prove
 (`!tys tms db k i j r ps. ~(k = 70) /\ ht_saved_rule tys tms (LENGTH db) k i j ps r
    ==> ht_permitted db (SOME r)`,
  REWRITE_TAC[ht_saved_rule;ht_permitted;option_INJ] THEN
  MESON_TAC[distinctness "ht_rule"]);;

let HT_FREE_STASH = prove
 (`!ctx tys tms db ns pending ps s.
    ht_stash ctx (tys,tms,db,ns,pending) ps s /\ ~(pending = NONE) ==>
    ?k x y r. pending = SOME r /\ k < 256 /\ ~(k = 0) /\
      ht_queued ctx k x y s /\ ht_saved_rule tys tms (LENGTH db) k x y ps r`,
  REWRITE_TAC[ht_stash] THEN MESON_TAC[]);;

let HT_FREE_ALLOWED = prove
 (`!db j v h p. ht_get db j h p /\ ALL (\t. ~ht_occurs t v) (ht_local_list h)
    ==> ht_permitted db (SOME(HAbs v j))`,
  REWRITE_TAC[ht_get;ht_permitted;option_INJ;injectivity "ht_rule"] THEN MESON_TAC[PAIR_EQ]);;

let HT_FREE_SKIP_KEEP = prove
 (`!s t. (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RSP t = read RSP s /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_free_pairs_spec =
 `!ps pc stack ctx ra cells ends room limit tys tms db ns pending h p.
    nonoverlapping (word(pc+101),140) (ht_visit_area stack,3145728) /\
    nonoverlapping (cells,8*room) (ht_visit_area stack,3145728) /\
    nonoverlapping (ends,8*(limit+1)) (ht_visit_area stack,3145728) /\ ~(pending = NONE) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_free_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RDI s = ctx /\
          ht_stash ctx (tys,tms,db,ns,pending) ps s /\ ht_visit_view ctx tms (ht_visit_area stack) s /\
          ht_proof_store ctx cells ends room limit tms (CONS (h,p) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+241) /\ read RSP s = stack /\ read RDI s = ctx /\
          ht_permitted db pending)
     (ht_visit_post stack)`;;

let HT_FREE_RUN_PAIRS = prove
 (ht_free_pairs_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    STRIP_ASSUME_TAC(MATCH_MP HT_FREE_STASH (CONJ th h)))) THEN
  ASM_CASES_TAC `k = 70` THENL
   [UNDISCH_TAC `ht_saved_rule tys tms (LENGTH (db:(term list#term)list)) k x y ps r` THEN
    ASM_REWRITE_TAC[ht_saved_rule;ht_distance;ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:term` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`db:(term list#term)list`;`y:num`] HT_BINARY_PARENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `a:term list`
      (X_CHOOSE_THEN `q:term` STRIP_ASSUME_TAC))] THEN
    MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`ra:int64`;`cells:int64`;`ends:int64`;
       `room:num`;`limit:num`;`tms:term list`;`CONS (h,p) (db:(term list#term)list)`;
       `x:num`;`y:num`;`v:term`;`a:term list`;`q:term`] HT_FREE_ABS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SLOT_CONS];DISCH_THEN HT_CHAIN_TAC] THENL
     [UNDISCH_TAC `ht_queued ctx k x y s` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN MATCH_MP_TAC HT_FREE_ALLOWED THEN MAP_EVERY EXISTS_TAC [`a:term list`;`q:term`] THEN
    UNDISCH_TAC `ht_get db (LENGTH db - 1 - y) a q` THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word k:int64`] HT_ABSOPEN_SKIP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      DISCH_THEN HT_CHAIN_TAC] THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[ht_free_mc;bytes_loaded_append;ht_queued]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_FREE_SKIP_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISJ2_TAC THEN MATCH_MP_TAC HT_FREE_OTHER THEN
      MAP_EVERY EXISTS_TAC [`tys:type list`;`tms:term list`;`k:num`;`x:num`;`y:num`;`ps:(num#num)list`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_VISIT_BEFORE THEN ASM_REWRITE_TAC[]]]);;

let HT_FREE_RUN = SPEC `[]:(num#num)list` HT_FREE_RUN_PAIRS;;
