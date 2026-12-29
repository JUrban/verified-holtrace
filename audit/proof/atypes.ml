(* The only type operand is the validated representation slot. The
   other inputs are the parameter spine, ordinal and live directory. *)
needs "../../proof/atypes_stamp.ml";;

let HT_AT_DIRECTORY_ADD = prove
 (`!ctx ds prior rs ptr mark s i ty.
    ht_b_directory ctx ds prior rs ptr mark s ==>
    ht_b_directory ctx ds (ht_add_graph prior i ty) rs ptr mark s`,
  REWRITE_TAC[ht_b_directory] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ht_add_graph];MATCH_MP_TAC HT_B_CATALOG_MONO] THEN
  EXISTS_TAC `prior:num->type->bool` THEN ASM_REWRITE_TAC[ht_add_graph] THEN SIMP_TAC[]);;

let ht_at_ids = new_definition
 `ht_at_ids prior k ts rep s =
    ht_asc_ids (ht_add_graph prior (val(read R11 s)) (ht_stamp k)) (ht_tyapp k ts) rep s`;;

let ht_atypes_spec =
 `!prior old layout us vs pc stack ra ds rs ptr mark k args u ts rep.
    ht_at_site layout pc stack /\ k < 2 EXP 64 /\ ht_slot us u rep ==>
    ensures x86
     (\s. ht_at_entry pc stack ra (FST layout) k args u s /\
          ht_b_directory (FST layout) ds prior rs ptr mark s /\
          ht_known (ht_add_graph prior (val args) (ht_tyargs ts)) old layout us vs s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ ht_known (ht_at_ids prior k ts rep s) old layout us vs s))
     (ht_at_frame layout stack)`;;

let HT_ATYPES_MACHINE = prove
 (ht_atypes_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let par = `ht_add_graph prior (val(args:int64)) (ht_tyargs ts)` in
  MP_TAC (INST [par,`prior:num->type->bool`] (SPEC_ALL HT_AT_STAMP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_AT_DIRECTORY_ADD THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_at_resume]) MP_TAC) ASSUME_TAC) THEN
  ASM_CASES_TAC `read RAX t = word 0` THEN ASM_REWRITE_TAC[] THENL
   [HT_CHAIN_TAC(SPEC_ALL HT_AT_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_AT_TAIL THEN EXISTS_TAC `t:x86state` THEN
    ASM_REWRITE_TAC[];DISCH_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_at_site]) THEN
  let stamped = list_mk_icomb "ht_add_graph"
    [par;`val(read RAX t)`;`ht_stamp k`] in
  MP_TAC (INST [stamped,`prior:num->type->bool`;`t:x86state`,`s:x86state`;`rep:type`,`ty:type`]
    (SPEC_ALL HT_AT_SLOT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`;`read RAX t`,`st:int64`;`w:int64`,`rt:int64`]
    (SPEC_ALL HT_AT_READY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AT_POP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_asc_base]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_directory]) THEN
  SUBGOAL_THEN `val(word mark:int64) = mark` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(INST [par,`prior:num->type->bool`;`mark:num`,`i:num`;`Ind`,`x:type`] (SPEC_ALL HT_CHN_BOUND)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_add_graph];ARITH_TAC];ALL_TAC] THEN
  let graph = list_mk_icomb "ht_add_graph"
    [stamped;`val(w:int64)`;`rep:type`] in
  MP_TAC (INST [graph,`prior:num->type->bool`;`pc+58`,`pc:num`;`read RAX t`,`st:int64`;
    `word mark:int64`,`mark:int64`;`w:int64`,`rt:int64`] (SPEC_ALL HT_ASCHEME_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_add_graph];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AT_SC_BYTES o check(fun h -> last(snd(strip_comb(concl h))) = `ht_atypes_mc`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_asc_state;ht_asc_regs;bytes_loaded;READ_COMPONENT_COMPOSE;ADD_CLAUSES] THEN
    MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `read RAX z = word 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MP_TAC o check(is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun h -> MATCH_MP_TAC HT_KNOWN_RESTRICT THEN
      EXISTS_TAC (hd(snd(strip_comb(concl h)))) THEN CONJ_TAC THENL [ACCEPT_TAC h;ALL_TAC])) THEN
    ASM_REWRITE_TAC[ht_at_ids;ht_asc_ids;ht_add_graph] THEN MESON_TAC[];
    MATCH_MP_TAC HT_AT_LAST THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AT_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;
