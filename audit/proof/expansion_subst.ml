(* The domain of S consists of user variables. A replacement term
   may use arbitrary constants in scope. Their expansions are closed. *)
needs "../proof/expansion_history.ml";;

let ht_dsub = new_definition
 `ht_dsub d il = MAP (\p. ht_delta d (FST p),SND p) il`;;

let ht_sub_ok = new_definition
 `ht_sub_ok env il <=>
    ALL (\p. ht_user_var (SND p) /\ ht_in_scope env (FST p)) il`;;

let HT_SUB_OK = prove
 (`!env i il. ht_legal env (HInst i il) ==> ht_sub_ok env il`,
  REWRITE_TAC[ht_legal;ht_named_permitted;ht_arguments;ht_sub_ok;ALL_APPEND;
    ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let HT_SUB_TYPED = prove
 (`!env d il. ht_values env d /\ ht_sub_ok env il /\
    (!s t. MEM (t,s) il ==> ?x ty. s = Var x ty /\ t has_type ty) ==>
    (!s t. MEM (t,s) (ht_dsub d il) ==> ?x ty. s = Var x ty /\ t has_type ty)`,
  REWRITE_TAC[ht_sub_ok;ht_dsub;GSYM ALL_MEM;MEM_MAP;EXISTS_PAIR_THM;PAIR_EQ;
    FORALL_PAIR_THM;GSYM HT_HAS_TYPE] THEN
  MESON_TAC[HT_DELTA_TYPE]);;

let HT_SUB_LOOKUP = prove
 (`!il env d x ty. ht_values env d /\ ht_sub_ok env il ==>
    let v = Var (ht_user x) ty in
    ht_in_scope env (REV_ASSOCD v il v) /\
    ht_delta d (REV_ASSOCD v il v) = REV_ASSOCD v (ht_dsub d il) v`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_sub_ok;ht_dsub;ALL;
    MAP;LET_DEF;LET_END_DEF;REV_ASSOCD] THEN CONJ_TAC THENL
   [SIMP_TAC[ht_values;ht_delta;HT_OPAQUE_USER];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]]);;

let HT_SUB_CONSTANT = prove
 (`!il env c ty. ht_sub_ok env il ==>
    REV_ASSOCD (Var (ht_const c) ty) il (Var (ht_const c) ty) = Var (ht_const c) ty`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_sub_ok;ALL;REV_ASSOCD] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[HT_CONST_RIGID]);;

let HT_REPLACE_CLOSED = prove
 (`!t f. (!v. ~ht_occurs t v) ==> ht_lreplace f t = t`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_occurs;ht_lreplace;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_lreplace_ref;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN MESON_TAC[];
    MESON_TAC[]]);;

let HT_REPLACE_BOTH = prove
 (`!t f g p q. (!v. ht_occurs t v ==> ht_lreplace f (g v) = ht_lreplace p (q v)) ==>
    ht_lreplace f (ht_lreplace g t) = ht_lreplace p (ht_lreplace q t)`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_occurs;ht_lreplace;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_lreplace_ref;ht_lreplace;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN MESON_TAC[];
    MESON_TAC[]]);;

let ht_value_subst_spec =
 `!env d il x ty.
    ht_values env d /\ ht_sub_ok env il /\ ht_in_scope env (Var x ty) ==>
    ht_lreplace (ht_dimage d) (ht_limage il (Var x ty)) =
    ht_lreplace (ht_limage (ht_dsub d il)) (ht_dimage d (Var x ty))`;;

let HT_VALUE_SUBST = prove
 (ht_value_subst_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_in_scope] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`il:(term#term)list`;`env:(string#term)list`;`d:term->term`;
      `x':string`;`ty:type`] HT_SUB_LOOKUP) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN (fun h ->
      STRIP_ASSUME_TAC h THEN FIRST_ASSUM (fun v ->
        MP_TAC(MATCH_MP HT_DELTA_LOCAL (CONJ v (CONJUNCT1 h))))) THEN
    FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_values] o
       check (fun h -> fst(strip_comb(concl h)) = `ht_values`)) THEN
    ASM_REWRITE_TAC[ht_dimage;ht_limage;ht_localize;ht_find_ref;ht_lreplace;ht_lreplace_ref] THEN MESON_TAC[];
    FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_eq o concl)) THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP HT_SUB_CONSTANT) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ht_dimage;ht_limage;ht_localize;ht_find_ref;ht_lreplace;ht_lreplace_ref] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HT_REPLACE_CLOSED THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC) o MATCH_MP HT_LOCAL_VAR_ONLY) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[HT_LOCAL_FREE;MEM;ht_values;HT_CLOSED]) THEN ASM_MESON_TAC[]]);;

let HT_DELTA_SUBST = prove
 (`!env d il t. ht_values env d /\ ht_sub_ok env il /\ ht_in_scope env t ==>
    ht_lreplace (ht_dimage d) (ht_localize (VSUBST il t) []) =
    ht_localize (VSUBST (ht_dsub d il) (ht_delta d t)) []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_LOCAL_VSUBST] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:term`;`env:(string#term)list`;`d:term->term`] HT_DELTA_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HT_REPLACE_BOTH THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC) o MATCH_MP HT_LOCAL_VAR_ONLY) THEN
  MATCH_MP_TAC HT_VALUE_SUBST THEN EXISTS_TAC `env:(string#term)list` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_LOCAL_FREE;MEM]) THEN
  ASM_REWRITE_TAC[ht_in_scope] THEN ASM_MESON_TAC[HT_SCOPE_FREE]);;
