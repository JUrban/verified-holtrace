(* The definition equation expands to reflexivity, up to alpha.
   All other steps use only the ten Model rules. *)
needs "../proof/expansion_rules.ml";;

let HT_LINST_SAME = prove
 (`!t. (!v. ht_occurs t v ==> ?x ty. v = Var x ty) ==> ht_linst [] t = t`,
  MATCH_MP_TAC ht_local_INDUCT THEN
  REWRITE_TAC[ht_occurs;ht_linst;HT_TYPE_SUBST_ID;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_inst_ref;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `a:term`) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_vinst;HT_TYPE_SUBST_ID];
    MESON_TAC[]]);;

let HT_EXPAND_BODY = prove
 (`!env d name rhs. ht_expands env d /\ ht_origin env name = SOME rhs ==>
    ACONV (ht_delta d (Var (ht_const name) (typeof rhs))) (ht_delta d rhs)`,
  REWRITE_TAC[ht_expands;GSYM HT_LOCAL_ACONV;ht_delta] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`name:string`;`rhs:term`;`[]:(type#type)list`]) THEN
  ASM_REWRITE_TAC[HT_TYPE_SUBST_ID] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HT_LINST_SAME THEN REWRITE_TAC[HT_LOCAL_VAR_ONLY]);;

let ht_expand_definition_spec =
 `!env d name rhs. ht_history env /\ ht_expands env d /\ ht_origin env name = SOME rhs ==>
    ht_lifted d [] (ht_defeq name rhs)`;;

let HT_EXPAND_DEFINITION = prove
 (ht_expand_definition_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [ht_exp_env;`name:string`;`rhs:term`] HT_HISTORY_ORIGIN) THEN
  MP_TAC(SPECL [ht_exp_env;`name:string`;`rhs:term`] HT_DEFEQ_SCOPE) THEN
  ASM_REWRITE_TAC[ht_defeq;HT_SCOPE_EQ] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_expands] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_expands`)) THEN
  REWRITE_TAC[ht_lifted;ht_defeq] THEN
  MAP_EVERY EXISTS_TAC [`[]:term list`;`ht_delta d rhs === ht_delta d rhs`] THEN
  REWRITE_TAC[HT_DEPS_NIL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1 prove_RULES) THEN ASM_MESON_TAC[HT_DELTA_WELL;HT_WT];ALL_TAC] THEN
  MP_TAC(SPECL [ht_exp_env;ht_exp_d;`ht_delta d rhs === ht_delta d rhs`;`ht_defeq name rhs`] HT_REPRESENTS) THEN
  REWRITE_TAC[ht_defeq] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[HT_SCOPE_EQ];DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`rhs:term`;ht_exp_env;ht_exp_d] HT_DELTA_TYPEOF) THEN
  MP_TAC(SPECL [ht_exp_env;ht_exp_d;`name:string`;`rhs:term`] HT_EXPAND_BODY) THEN
  ASM_REWRITE_TAC[GSYM HT_LOCAL_ACONV] THEN
  REWRITE_TAC[equation;ht_delta;ht_localize;typeof] THEN MESON_TAC[]);;

let HT_EXPAND_PROOF = prove
 (`!env h p. ht_proves env h p ==>
    ALL (ht_in_scope env) (CONS p h) /\ !d. ht_expands env d ==> ht_expanded d h p`,
  MATCH_MP_TAC ht_proves_INDUCT THEN REWRITE_TAC[ALL] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC HT_LIFTED_MATCH THEN MAP_EVERY EXISTS_TAC
      [ht_exp_env;`[]:term list`;`ht_defeq name rhs`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_EXPAND_DEFINITION;ht_expands];
    MATCH_MP_TAC HT_LIFTED_MATCH THEN MAP_EVERY EXISTS_TAC
      [ht_exp_env;`h:term list`;`p:term`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ht_expands];MATCH_MP_TAC HT_EXPAND_STEP] THEN
    MAP_EVERY EXISTS_TAC [`r:ht_rule`;ht_exp_env;ht_exp_db] THEN ASM_REWRITE_TAC[ht_parents] THEN
    ASM_MESON_TAC[]]);;

let HT_CONSERVATIVE = prove
 (`!env p. ht_proves env [] p ==>
    ([] |- ht_delta (ht_interpret env) p) /\ ([] |= ht_delta (ht_interpret env) p)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let d = MATCH_MP HT_INTERPRET (CONJUNCT1(MATCH_MP HT_PROVES_FORMED h)) in
    MP_TAC(MATCH_MP (CONJUNCT2(MATCH_MP HT_EXPAND_PROOF h)) d)) THEN
  REWRITE_TAC[ht_expanded;HT_DEPS_NIL] THEN MESON_TAC[HOL_IS_SOUND]);;

let HT_OPAQUE_EXPANDED = prove
 (`!bs env p. ht_opaque_check bs = SOME(env,[],p) ==>
    ht_history env /\ ht_proves env [] p /\
    ([] |- ht_delta (ht_interpret env) p) /\ ([] |= ht_delta (ht_interpret env) p)`,
  MESON_TAC[HT_OPAQUE_SOUND;HT_CONSERVATIVE]);;
