(* The f constructor checks the first child of the new Abs node.
   F checks the term slot in the pending inference. *)
needs "../outer-proof/opaque_sources.ml";;

let ht_og_f_spec =
 `!pc ctx tms x ty b.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+916) /\ read RBX s = ctx /\
          ht_og_ready ctx (CONS (Abs x ty b) tms) s)
     (ht_og_accept pc 1017 (ht_user_var (Var x ty))) ht_og_saved`;;

let ht_og_rule_spec =
 `!pc ctx tms i tm. ht_slot tms i tm ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+893) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
          ht_og_ready ctx tms s)
     (ht_og_accept pc 1017 (ht_user_var tm)) ht_og_saved`;;

let HT_OG_CODE = prove
 (`!pc ctx s t. bytes_loaded s (word pc) ht_opaquegate_mc /\
    read RBX s = ctx /\ ht_og_saved s t
    ==> bytes_loaded t (word pc) ht_opaquegate_mc /\ read RBX t = ctx`,
  REWRITE_TAC[ht_og_saved;ht_claim_regs;bytes_loaded;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let ht_og_finish =
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_og_saved s v` ASSUME_TAC THENL [ht_og_join `u:x86state`;ALL_TAC] THEN
  REWRITE_TAC[ht_og_more;ht_og_accept;ht_og_cursor] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [ht_og_now THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`s:x86state`;`v:x86state`] HT_OG_CODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  HT_CHAIN_TAC(SPEC `pc:num` HT_OG_DONE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_OG_SAVED)) THEN
  ht_og_now THEN ASM_REWRITE_TAC[] THEN ht_og_join `v:x86state`;;

let HT_OG_RULE = prove
 (ht_og_rule_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`word i:int64`;`read RSI s`] HT_OG_FIRST) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN ht_og_step `u:x86state` THEN ht_og_same `u:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`tms:term list`;`i:num`;`tm:term`;
                `read RSI s`;`word 0:int64`] HT_OG_SOURCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ht_og_finish]);;

let HT_OG_BINDER = prove
 (`!ctx tms x ty b s. ht_og_ready ctx (CONS (Abs x ty b) tms) s /\
    ht_og_is_user ctx (ht_hi31 (ht_ex_read ctx 64
          (word_ushr (ht_og_slot ctx (LENGTH tms) s) 32) s)) s
    ==> ht_user_var (Var x ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_og_ready] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`LENGTH(tms:term list)`;`Abs x ty b`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ht_slot;LENGTH;ARITH_RULE `SUC n - 1 - n = 0`;EL;HD] THEN ARITH_TAC;
    ASM_MESON_TAC[]]);;

let HT_OG_F = prove
 (ht_og_f_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let slot = `ht_og_slot ctx (LENGTH(tms:term list)) s` in
  let key = `ht_ex_read ctx 64 (word_ushr (ht_og_slot ctx (LENGTH(tms:term list)) s) 32) s` in
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`read (memory :> bytes64 (word_add ctx (word 120))) s`;
    `read (memory :> bytes64 (word_add ctx (word 64))) s`;`LENGTH(tms:term list)`;slot;key;
    `read RSI s`] HT_OG_ABS) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_ready;LENGTH] (ASSUME
   `ht_og_ready ctx (CONS (Abs x ty b) tms) s`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_og_slot;ht_ex_read];ALL_TAC] THEN ht_og_step `u:x86state` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;mk_comb(`ht_hi31`,key);`read RSI s`;`word 0:int64`;
    `ht_user_var (Var x ty)`] HT_OG_IDENT) THENL
   [MP_TAC(SPECL [`pc:num`;`ctx:int64`;`s:x86state`;`u:x86state`] HT_OG_CODE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    ASM_REWRITE_TAC[ht_og_is_user;ht_ex_read;READ_COMPONENT_COMPOSE] THEN
    MP_TAC(SPECL [`ctx:int64`;`tms:term list`;`x:string`;`ty:type`;`b:term`;`s:x86state`] HT_OG_BINDER) THEN
    ASM_REWRITE_TAC[ht_og_is_user;ht_ex_read;READ_COMPONENT_COMPOSE];
    ht_og_finish]);;
