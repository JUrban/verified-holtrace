(* Opaque constants use the existing named term representation. A use
   checks the declared type scheme without traversing the definition. *)
needs "../proof/named.ml";;
needs "../proof/claim_set.ml";;

let ht_specializes = new_definition
 `ht_specializes env name ty <=>
    ht_bind (ht_origin env name)
      (\r. SOME(TYPE_SUBST (ht_bindings (typeof r) ty) (typeof r) = ty)) = SOME T`;;

let HT_SPECIALIZES = prove
 (`!env name ty. ht_specializes env name ty <=>
    ?rhs sub. ht_origin env name = SOME rhs /\ TYPE_SUBST sub (typeof rhs) = ty`,
  REWRITE_TAC[ht_specializes;HT_BIND;option_INJ;HT_TYPE_INSTANCE] THEN MESON_TAC[]);;

let ht_in_scope = new_recursive_definition term_RECURSION
 `(ht_in_scope env (Var s ty) <=>
      (?x. s = ht_user x) \/ (?c. s = ht_const c /\ ht_specializes env c ty)) /\
  (ht_in_scope env (Equal ty) <=> T) /\
  (ht_in_scope env (Select ty) <=> T) /\
  (ht_in_scope env (Comb f x) <=> ht_in_scope env f /\ ht_in_scope env x) /\
  (ht_in_scope env (Abs s ty b) <=> (?x. s = ht_user x) /\ ht_in_scope env b)`;;

let HT_OPAQUE_USER = prove
 (`!env x ty. ht_in_scope env (Var (ht_user x) ty)`,
  REWRITE_TAC[ht_in_scope;HT_NAMESPACES] THEN MESON_TAC[]);;

let HT_OPAQUE_CONST = prove
 (`!env name ty. ht_in_scope env (Var (ht_const name) ty) <=> ht_specializes env name ty`,
  REWRITE_TAC[ht_in_scope] THEN MESON_TAC[HT_NAMESPACES]);;

let ht_closed_rhs = new_definition
 `ht_closed_rhs tm <=> !x ty. ~VFREE_IN (Var (ht_user x) ty) tm`;;

let ht_intro = new_definition
 `ht_intro env name rhs <=>
    ht_fresh env name /\ ht_wt rhs /\ ht_in_scope env rhs /\ ht_closed_rhs rhs /\
    ALL (\x. MEM x (ht_tyvars (typeof rhs))) (ht_tmvars rhs)`;;

let ht_history = new_recursive_definition list_RECURSION
 `(ht_history [] <=> T) /\
  (ht_history (CONS p env) <=> ht_history env /\ ht_intro env (FST p) (SND p))`;;

let HT_ORIGIN_MEMBER = prove
 (`!env name rhs. ht_origin env name = SOME rhs ==> MEM name (MAP FST env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_origin;option_DISTINCT;MAP;MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_OLD_ORIGIN = prove
 (`!env name rhs c t. ht_fresh env name /\ ht_origin env c = SOME t
    ==> ht_origin (CONS (name,rhs) env) c = SOME t`,
  REWRITE_TAC[ht_fresh;ht_origin] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[HT_ORIGIN_MEMBER]);;

let HT_SCOPE_WEAKEN = prove
 (`!env name rhs. ht_fresh env name ==>
     !t. ht_in_scope env t ==> ht_in_scope (CONS (name,rhs) env) t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_scope;HT_SPECIALIZES] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN ASM_MESON_TAC[HT_OLD_ORIGIN]);;

let HT_HISTORY_ORIGIN = prove
 (`!env name rhs. ht_history env /\ ht_origin env name = SOME rhs ==>
    ht_wt rhs /\ ht_in_scope env rhs /\ ht_closed_rhs rhs /\
    ALL (\x. MEM x (ht_tyvars (typeof rhs))) (ht_tmvars rhs)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_history;ht_origin;option_DISTINCT;ht_intro] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_INJ] THEN REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_var o rhs o concl))) THEN
  ASM_MESON_TAC[HT_SCOPE_WEAKEN]);;

let ht_defeq = new_definition
 `ht_defeq name rhs = (Var (ht_const name) (typeof rhs) === rhs)`;;

let HT_TYPE_SUBST_ID = prove
 (`!ty. TYPE_SUBST [] ty = ty`,
  MATCH_MP_TAC type_INDUCT THEN SIMP_TAC[TYPE_SUBST;REV_ASSOCD]);;

let HT_DEFEQ_SCOPE = prove
 (`!env name rhs. ht_history env /\ ht_origin env name = SOME rhs ==>
     ht_in_scope env (ht_defeq name rhs) /\ ht_wt (ht_defeq name rhs) /\
     typeof (ht_defeq name rhs) = Bool`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    STRIP_ASSUME_TAC h THEN STRIP_ASSUME_TAC(MATCH_MP HT_HISTORY_ORIGIN h)) THEN
  ASM_REWRITE_TAC[ht_defeq;equation;ht_in_scope;ht_wt;typeof;codomain] THEN
  ASM_MESON_TAC[HT_SPECIALIZES;HT_TYPE_SUBST_ID]);;
