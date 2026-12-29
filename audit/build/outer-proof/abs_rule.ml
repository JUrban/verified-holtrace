(* ABS is selected by opcode 70 and preserves the parent's hypothesis set. *)
needs "../outer-proof/absload.ml";;
needs "../outer-proof/permitted.ml";;
needs "../outer-proof/setone.ml";;
needs "../outer-proof/guard.ml";;

let ht_guardabs_mc = define_assert_from_elf "ht_guardabs_mc" "../guardabs.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x46;0x0f;0x85;0xbc;0x02;
   0x00;0x00]);;

let HT_GUARDABS_EXEC = X86_MK_EXEC_RULE ht_guardabs_mc;;

let ht_absbody_mc = new_definition
 `ht_absbody_mc = APPEND ht_absload_mc (APPEND ht_absequal_mc ht_abssets_mc)`;;

let ht_absrule_mc = new_definition
 `ht_absrule_mc = APPEND ht_guardabs_mc ht_absbody_mc`;;

let HT_ABSLOAD_FRAME = prove
 (`!s t. ht_absload_frame s t ==> read memory t = read memory s /\ ht_claim_regs s t /\
      read RSP t = read RSP s /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_claim_regs;ht_absload_frame] THEN HT_READ_FRAME_TAC);;

let HT_ABSBODY_LENGTH = prove
 (`LENGTH ht_absbody_mc = 700`,
  REWRITE_TAC[ht_absbody_mc;ht_absequal_mc;ht_abssets_mc;LENGTH_APPEND;
    fst HT_ABSLOAD_EXEC;fst HT_EQUATION_EXEC;fst HT_HOLDCLAIM_EXEC;fst HT_ABSMATCH_EXEC;
    fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;fst HT_SETONE_EXEC;fst HT_WEAVE_EXEC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_ABSBODY_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_absbody_mc <=>
           bytes_loaded s (word pc) ht_absload_mc /\
           bytes_loaded s (word(pc+79)) ht_absequal_mc /\
           bytes_loaded s (word(pc+378)) ht_abssets_mc`,
  REWRITE_TAC[ht_absbody_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_ABSLOAD_EXEC;prove(`LENGTH ht_absequal_mc = 299`,
       REWRITE_TAC[ht_absequal_mc;LENGTH_APPEND;fst HT_EQUATION_EXEC;fst HT_HOLDCLAIM_EXEC;
        fst HT_ABSMATCH_EXEC] THEN ARITH_TAC)] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_absbody_spec = `ht_permitted_validator ht_absbody_mc 70`;;

let HT_ABSBODY = prove
 (ht_absbody_spec,
  REWRITE_TAC[ht_permitted_validator;ht_saved_rule;ht_distance;ARITH_EQ;
     ht_indexed_view;ht_proof_store;LENGTH;ensures;HT_ABSBODY_BYTES;ht_queued] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `binder:term`
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) (LABEL_TAC "allowed")) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ctx:int64`;`nodes:num->term->bool`;`s:x86state`] HT_ENCODED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let db = `db:(term list#term)list` and n = `LENGTH(db:(term list#term)list)` in
  let parent i a p = MP_TAC(SPECL [db;i] HT_BINARY_PARENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN a (X_CHOOSE_THEN p STRIP_ASSUME_TAC))] in
  parent `right:num` `b:term list` `y:term` THEN
  let range i a p u v =
    MP_TAC(SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
      `CONS (h,p) (db:(term list#term)list)`;`s:x86state`;`slots:int64`;`types:num->type->bool`;
      `nodes:num->term->bool`;`ws:int64 list`;i;a;p;`nb:int64`;`tb:int64`;`mb:int64`;
      `names:num->string->bool`;`cache:int64`;`f:ht_local->int64`;`g:int64->ht_local`] HT_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SLOT_CONS] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN u (X_CHOOSE_THEN v (fun th ->
        ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP HT_RANGE_CONCLUSION th))))] in

  range `right:num` `b:term list` `y:term` `ub:num` `vb:num` THEN
  range n `h:term list` `p:term` `u:num` `v:num` THEN
  let adr v = subst[v,`v:num`] `ht_cell cells v` in
  let slot v = subst[adr v,`p:int64`] `read (bytes64 p) (read memory s)`
  and packed v = subst[adr v,`p:int64`] `ht_flat_slot slots p (read memory s)` in
  let bind = `read (memory :> bytes64 (ht_cell slots left)) s` in
  let vs = [`vb:num`;`v:num`] in
  SUBGOAL_THEN `ht_reference types nodes binder (read (memory :> bytes64 (ht_cell slots left)) s)`
    ASSUME_TAC THENL
   [REWRITE_TAC[ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
    MAP_EVERY EXISTS_TAC [`tms:term list`;`ws:int64 list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_slot] o
    check (fun th -> concl th = `ht_slot tms left (binder:term)`)) THEN
  REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_conclusion_slot] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_conclusion_slot`))) THEN
  MP_TAC(SPECL ([`pc:num`;`ctx:int64`;`slots:int64`;`cells:int64`;`ends:int64`;`mb:int64`;
    `left:num`;`right:num`;n] @ vs @ map slot vs @ [bind] @ map packed vs) HT_ABSLOAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE;ht_cell]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;ht_cell;ht_flat_slot];ALL_TAC] THEN
  X_GEN_TAC `w:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_ABSLOAD_FRAME)) THEN
  MP_TAC(SPECL [`pc+79`;`stack:int64`;`ctx:int64`;`ra:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
     `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;`binder:term`;
     `y:term`;`p:term`;bind;packed `vb:num`;packed `v:num`] HT_ABSEQUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [SUBGOAL_THEN `ht_goal_graph nb tb mb names types nodes w` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_GOAL_GRAPH_MEMORY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE]];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN STRIP_ASSUME_TAC)
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THENL
   [MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs];ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if fst(strip_comb(concl th)) = `ht_abs_concludes` then
     let h = REWRITE_RULE[ht_abs_concludes] th in
     ASSUME_TAC(CONJUNCT1 h) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 h))
    else failwith "conclusion") THEN
  MP_TAC(SPECL [`pc+378`;`stack:int64`;`ctx:int64`;`ra:int64`;`slots:int64`;`cache:int64`;
    `cells:int64`;`ends:int64`;`tb:int64`;`types:num->type->bool`;`nodes:num->term->bool`;
    `read memory s`;`f:ht_local->int64`;`g:int64->ht_local`;`right:num`;
    `LENGTH(db:(term list#term)list)`;`b:term list`;`h:term list`;`y:term`;`p:term`;
    `ht_localize p []`;`ub:num`;`vb:num`;`u:num`;`v:num`] HT_ABSSETS_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE;
       ARITH_RULE `(pc+79)+299=pc+378`]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs])) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_ABS_DIRECT THEN
  MAP_EVERY EXISTS_TAC [`b:term list`;`y:term`] THEN
  UNDISCH_TAC `ht_get db (LENGTH db - 1 - right) b y` THEN
  REMOVE_THEN "allowed" MP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_ABS_GUARD = prove
 (`ht_guard ht_guardabs_mc 70 700`,ht_guard_tac HT_GUARDABS_EXEC 70);;

let HT_ABS_VALIDATOR = prove
 (`ht_permitted_validator ht_absrule_mc 70`,
  REWRITE_TAC[ht_absrule_mc] THEN MATCH_MP_TAC HT_PERMITTED_SKIP THEN
  REWRITE_TAC[HT_ABSBODY;MATCH_MP HT_GUARD_ENTER HT_ABS_GUARD]);;

let HT_ABS_SKIP = prove
 (`!k. ~(word k:int64 = word 70) ==> ht_skip_validator ht_absrule_mc k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_absrule_mc] THEN
  MATCH_MP_TAC HT_GUARD_SKIP THEN MAP_EVERY EXISTS_TAC [`70`;`700`] THEN
  ASM_REWRITE_TAC[HT_ABS_GUARD;HT_ABSBODY_LENGTH]);;
