(* Combine both DAG reads with the dictionary probe and the instance check.
   Only the stack scratch may change, including the two nested calls. *)
needs "../outer-proof/opaque_probe.ml";;
needs "../outer-proof/scheme_return.ml";;

let ht_od_data = new_definition
 `ht_od_data pc stack ra ctx ptr nc tb env tms names types nodes s <=>
    bytes_loaded s (word pc) ht_opaquegate_mc /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word(LENGTH tms) /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = ptr /\
    ht_od_table ptr nc env tms s /\ ht_od_graph ctx names types nodes s /\
    (!i t. ht_slot tms i t ==> nodes (val(word_ushr (ht_og_slot ctx i s) 32)) t) /\
    ht_poly_site (pc+2197) stack tb names types s`;;

let ht_od_site = new_definition
 `ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s <=>
    nonoverlapping (word pc,3578) (word_sub stack (word 8),8) /\ LENGTH tms < 2 EXP 64 /\
    ht_codes names /\ (!i name. names i name ==> i <= nc) /\ read RBX s = ctx /\
    (!u. ht_visit_post stack s u ==> ht_od_data pc stack ra ctx ptr nc tb env tms names types nodes u)`;;

let HT_OD_SITE_READ = prove
 (`!pc stack ra ctx ptr nc tb env tms names types nodes s.
    ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s ==>
    ht_od_data pc stack ra ctx ptr nc tb env tms names types nodes s`,
  REWRITE_TAC[ht_od_site] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[ht_visit_post;ht_claim_regs;ht_protected]);;

let HT_OD_ADVANCE = prove
 (`!pc stack ra ctx ptr nc tb env tms names types nodes s t.
    ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s /\ ht_visit_post stack s t ==>
    ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes t`,
  REWRITE_TAC[ht_od_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RULE_ASSUM_TAC (REWRITE_RULE[ht_visit_post;ht_claim_regs]) THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_od_accept = new_definition
 `ht_od_accept stack ra prop t <=>
    read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
    (read RAX t = word 0 \/ read RAX t = word 1 /\ prop)`;;

let ht_od_args = [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`ptr:int64`;`nc:num`;
  `tb:int64`;`env:(string#term)list`;`tms:term list`;`names:num->string->bool`;
  `types:num->type->bool`;`nodes:num->term->bool`];;

let ht_od_facts args st =
  let h = ASSUME(list_mk_comb(`ht_od_site`,args@[st])) in
  MAP_EVERY ASSUME_TAC(butlast(CONJUNCTS(REWRITE_RULE[ht_od_site] h))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_od_data](MATCH_MP HT_OD_SITE_READ h));;

let ht_od_advance args s t =
  MP_TAC(SPECL(args@[s;t]) HT_OD_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN ht_od_facts args t;;

let ht_od_lift mid =
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC mid THEN ASM_REWRITE_TAC[];;

let HT_OD_FAIL = prove
 (`!pc stack ra ctx ptr nc tb env tms names types nodes prop.
    ensures x86
     (\s. ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s /\
          read RIP s = word(pc+737) /\ read RSP s = stack)
     (ht_od_accept stack ra prop) (ht_visit_post stack)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_od_facts ht_od_args `s:x86state` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_OD_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_sm_post] o MATCH_MP (SPEC `stack:int64` HT_SM_RETURN_KEEP))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_od_accept]);;

let ht_od_reject mid =
  HT_CHAIN_TAC(SPECL(ht_od_args@[`ht_guarded_origin env name ty`]) HT_OD_FAIL) THENL
   [ASM_REWRITE_TAC[];ht_od_lift mid];;

let ht_od_check_spec =
 `!pc stack ra ctx ptr nc tb env tms names types nodes i j a b name other rhs ty.
    names (val i) name /\ types (val b) ty /\ names (val j) other /\
    types (val a) (typeof rhs) /\ ht_origin env other = SOME rhs ==>
    ensures x86
     (\s. ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s /\
          read RIP s = word(pc+283) /\ read RSP s = stack /\
          read R14 s = i /\ read R15 s = b /\ read RAX s = j /\ read RSI s = a)
     (ht_od_accept stack ra (ht_guarded_origin env name ty)) (ht_visit_post stack)`;;

let HT_OD_CHECK = prove
 (ht_od_check_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_od_facts ht_od_args `s:x86state` THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`tb:int64`;`i:int64`;`j:int64`;`a:int64`;`b:int64`]
    HT_OD_TEST) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OD_STABLE))) THEN
  ht_od_advance ht_od_args `s:x86state` `t:x86state` THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ALL_TAC;ht_od_reject `t:x86state`] THEN
  SUBGOAL_THEN `name:string = other` SUBST_ALL_TAC THENL
   [MP_TAC(CONJUNCT1(REWRITE_RULE[ht_codes](ASSUME `ht_codes (names:num->string->bool)`))) THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`pc+2197`;`stack:int64`;`tb:int64`;`names:num->string->bool`;`types:num->type->bool`;
      `a:int64`;`b:int64`;`env:(string#term)list`;`other:string`;`rhs:term`;`ty:type`;`ra:int64`]
      HT_SCHEME_DEFINED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[GSYM ht_od_accept]) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_od_find_spec =
 `!pc stack ra ctx ptr nc tb env tms names types nodes i b u name ty.
    names (val i) name /\ types (val b) ty /\ ht_od_record env tms u /\ ~(u = word 0) ==>
    ensures x86
     (\s. ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s /\
          read RIP s = word(pc+269) /\ read RSP s = stack /\
          read R14 s = i /\ read R15 s = b /\ read RAX s = u)
     (ht_od_accept stack ra (ht_guarded_origin env name ty)) (ht_visit_post stack)`;;

let HT_OD_FIND = prove
 (ht_od_find_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_od_facts ht_od_args `s:x86state` THEN
  MP_TAC(REWRITE_RULE[ht_od_record](ASSUME `ht_od_record env tms u`)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `other:string`
    (X_CHOOSE_THEN `rhs:term` STRIP_ASSUME_TAC))) THEN
  HT_CHAIN_TAC(MATCH_MP (SPECL [`pc:num`;`ctx:int64`;
    `read (memory :> bytes64 (word_add ctx (word 120))) s`;`stack:int64`;`k:num`;
    `ht_og_slot ctx k s`] HT_OD_LOOKUP)
    (CONJ (ASSUME `SUC k < 2 EXP 64`)
      (ASSUME `nonoverlapping (word pc:int64,3578) (word_sub stack (word 8),8)`))) THENL
   [ASM_REWRITE_TAC[ht_og_slot];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_OD_CALL)) THEN
  ht_od_advance ht_od_args `s:x86state` `t:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word_sub stack (word 8):int64`;`word(pc+283):int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ht_og_slot ctx k s`;`other:string`;`rhs:term`] HT_OD_INTRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OD_POST))) THEN
  ht_od_advance ht_od_args `t:x86state` `v:x86state` THEN
  MP_TAC(SPECL (ht_od_args@[`i:int64`;`read RAX v`;`read RSI v`;`b:int64`;`name:string`;
    `other:string`;`rhs:term`;`ty:type`]) HT_OD_CHECK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`];ALL_TAC] THEN
  ht_od_lift `v:x86state` THEN MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[]);;

let ht_od_use_spec =
 `!pc stack ra ctx ptr nc tb env tms names types nodes i b name ty.
    names (val i) name /\ types (val b) ty ==>
    ensures x86
     (\s. ht_od_site pc stack ra ctx ptr nc tb env tms names types nodes s /\
          read RIP s = word(pc+243) /\ read RSP s = stack /\ read RAX s = i /\ read RSI s = b)
     (ht_od_accept stack ra (ht_guarded_origin env name ty)) (ht_visit_post stack)`;;

let HT_OD_USE = prove
 (ht_od_use_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_od_facts ht_od_args `s:x86state` THEN
  let u = `read (memory :> bytes64 (ht_cell ptr (val (i:int64)))) s` in
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`ptr:int64`;`i:int64`;`b:int64`;u] HT_OD_PROBE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OD_STABLE))) THEN
  ht_od_advance ht_od_args `s:x86state` `t:x86state` THEN
  COND_CASES_TAC THEN STRIP_TAC THENL [ht_od_reject `t:x86state`;ALL_TAC] THEN
  MP_TAC(SPECL (ht_od_args@[`i:int64`;`b:int64`;u;`name:string`;`ty:type`]) HT_OD_FIND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SPEC `val (i:int64)`
      (REWRITE_RULE[ht_od_table](ASSUME `ht_od_table ptr nc env tms s`))) THEN ASM_MESON_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ht_od_lift `t:x86state`]);;

let ht_od_resolve_spec =
 `!pc stack ra ctx ptr nc tb env more names types nodes name ty.
    ~(name = "") ==>
    ensures x86
     (\s. ht_od_site pc stack ra ctx ptr nc tb env (CONS (Var (ht_const name) ty) more) names types nodes s /\
          read RIP s = word(pc+218) /\ read RSP s = stack)
     (ht_od_accept stack ra (ht_guarded_origin env name ty)) (ht_visit_post stack)`;;

let HT_OD_RESOLVE = prove
 (ht_od_resolve_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  let args = map (vsubst [`CONS (Var (ht_const name) ty) more`,`tms:term list`]) ht_od_args in
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_od_facts args `s:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`read (memory :> bytes64 (word_add ctx (word 120))) s`;
    `stack:int64`;`LENGTH (more:term list)`;`ht_og_slot ctx (LENGTH (more:term list)) s`] HT_OD_BEGIN) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[ht_og_slot];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_OD_CALL)) THEN
  ht_od_advance args `s:x86state` `t:x86state` THEN
  MP_TAC(SPECL [`pc:num`;`ctx:int64`;`word_sub stack (word 8):int64`;`word(pc+243):int64`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `word_ushr (ht_og_slot ctx (LENGTH (more:term list)) s) 32`;`name:string`;`ty:type`] HT_OD_SYMBOL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ht_slot;LENGTH;LT;ARITH_RULE `SUC n - 1 - n = 0`;EL;HD] THEN ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_OD_POST))) THEN
  ht_od_advance args `t:x86state` `v:x86state` THEN
  MP_TAC(SPECL (args@[`read RAX v`;`read RSI v`;`name:string`;`ty:type`]) HT_OD_USE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`];ALL_TAC] THEN
  ht_od_lift `v:x86state` THEN MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[]);;
