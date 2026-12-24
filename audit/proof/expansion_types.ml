(* Specializing a polymorphic abbreviation twice must agree with
   specializing it once at the final type, including under binders. *)
needs "../proof/opaque_stream.ml";;
needs "../proof/local_inst.ml";;

let ht_tchain = new_definition
 `ht_tchain a b =
    APPEND (MAP (\p. TYPE_SUBST b (FST p),SND p) a) b`;;

let HT_TCHAIN_VAR = prove
 (`!a b x. TYPE_SUBST (ht_tchain a b) (Tyvar x) =
           TYPE_SUBST b (TYPE_SUBST a (Tyvar x))`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_tchain;MAP;APPEND;
    TYPE_SUBST;REV_ASSOCD] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TCHAIN = prove
 (`!ty a b. TYPE_SUBST (ht_tchain a b) ty = TYPE_SUBST b (TYPE_SUBST a ty)`,
  MATCH_MP_TAC type_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[HT_TCHAIN_VAR];REWRITE_TAC[TYPE_SUBST];REWRITE_TAC[TYPE_SUBST];
    SIMP_TAC[TYPE_SUBST]]);;

let HT_TCHAIN_REF = prove
 (`!v env a b. (?x ty. v = Var x ty) ==>
    ht_inst_ref b (ht_inst_ref a (ht_find_ref env v)) =
    ht_inst_ref (ht_tchain a b) (ht_find_ref env v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPEC `ht_find_ref env (Var x ty)` (cases "ht_local_ref")) THEN DISCH_THEN(DISJ_CASES_THEN (CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_inst_ref;ht_local_ref_INJ] THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [HT_REF_FREE]) THEN
  DISCH_THEN (SUBST1_TAC o SYM o CONJUNCT1) THEN REWRITE_TAC[ht_vinst;HT_TCHAIN]);;

let HT_TCHAIN_LOCAL = prove
 (`!t env a b.
    ht_linst b (ht_linst a (ht_localize t env)) =
    ht_linst (ht_tchain a b) (ht_localize t env)`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_localize;ht_linst;HT_TCHAIN;ht_local_INJ] THEN
  SIMP_TAC[] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC HT_TCHAIN_REF THEN MESON_TAC[]);;

let HT_TY_AGREE_REF = prove
 (`!env x ty a b. TYPE_SUBST a ty = TYPE_SUBST b ty ==>
    ht_inst_ref a (ht_find_ref env (Var x ty)) =
    ht_inst_ref b (ht_find_ref env (Var x ty))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ht_find_ref env (Var x ty)` (cases "ht_local_ref")) THEN
  DISCH_THEN(DISJ_CASES_THEN (CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_inst_ref;ht_local_ref_INJ] THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [HT_REF_FREE]) THEN
  DISCH_THEN (SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[ht_vinst]);;

let HT_TY_AGREE_LOCAL = prove
 (`!t env a b.
    (!x. MEM x (ht_tmvars t) ==> TYPE_SUBST a (Tyvar x) = TYPE_SUBST b (Tyvar x)) ==>
    ht_linst a (ht_localize t env) = ht_linst b (ht_localize t env)`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_localize;ht_linst;ht_tmvars;MEM_APPEND;ht_local_INJ] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[HT_TYVARS_SUBST;HT_TY_AGREE_REF]);;
