(* The c branch preserves the symbol and just checks the requested
   instance type. The f branch must distinguish a variable from a
   constant, even when the two have the same printed name and type. *)
needs "../proof/opaque_read.ml";;

let ht_binder_ok = new_recursive_definition term_RECURSION
 `(ht_binder_ok (Var s ty) <=> T) /\
  (ht_binder_ok (Equal ty) <=> T) /\
  (ht_binder_ok (Select ty) <=> T) /\
  (ht_binder_ok (Comb f x) <=> T) /\
  (ht_binder_ok (Abs s ty b) <=> ht_user_var (Var s ty))`;;

let ht_opaque_node = new_definition
 `ht_opaque_node env tms tag ty rest =
    if tag = 100 then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_user s) ty))
    else ht_try (ht_typed_node tms tag ty rest)
      (if tag = 99 then
         ht_bind (ht_symbol rest) (\s.
           if ht_specializes env s ty then SOME(Var (ht_const s) ty) else NONE)
       else NONE)`;;

let ht_opaque_term = new_recursive_definition list_RECURSION
 `(ht_opaque_term env tys tms [] = NONE) /\
  (ht_opaque_term env tys tms (CONS tag args) =
     ht_bind (ht_read_index (LENGTH tys) args) (\p.
     ht_bind (ht_opaque_node env tms tag (EL (FST p) tys) (SND p)) (\t.
       if ht_wt t /\ typeof t = EL (FST p) tys /\ ht_binder_ok t
       then SOME t else NONE)))`;;

let HT_TYPED_SCOPE = prove
 (`!env tms tag ty rest t.
    ALL (ht_in_scope env) tms /\ ~(tag = 100) /\
    ht_typed_node tms tag ty rest = SOME t /\ ht_binder_ok t ==>
    ht_in_scope env t`,
  REWRITE_TAC[HT_TYPED_NODE] THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_in_scope] THEN TRY (UNDISCH_TAC `~(tag = 100)` THEN ASM_REWRITE_TAC[]) THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SCOPE_IDS (CONJ h th)))) THEN
  UNDISCH_TAC `ht_binder_ok t` THEN ASM_REWRITE_TAC[ht_binder_ok;HT_USER_VAR;MAP;ALL] THEN
  MESON_TAC[]);;

let HT_OPAQUE_NODE = prove
 (`!env tms tag ty rest t.
    ALL (ht_in_scope env) tms /\ ht_opaque_node env tms tag ty rest = SOME t /\
    ht_binder_ok t ==> ht_in_scope env t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_opaque_node] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[HT_BIND;option_INJ] THEN MESON_TAC[HT_OPAQUE_USER];ALL_TAC] THEN
  MP_TAC (ISPEC `ht_typed_node tms tag ty rest` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:term` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_try;option_INJ] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[ht_try;HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT] THEN
    ASM_MESON_TAC[HT_OPAQUE_CONST];
    STRIP_TAC THEN MATCH_MP_TAC HT_TYPED_SCOPE THEN
    MAP_EVERY EXISTS_TAC [`tms:term list`;`tag:num`;`ty:type`;`rest:num list`] THEN ASM_MESON_TAC[]]);;

let HT_OPAQUE_TERM = prove
 (`!env tys tms line t.
    ALL (ht_in_scope env) tms /\ ht_opaque_term env tys tms line = SOME t
    ==> ht_wt t /\ ht_in_scope env t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_opaque_term;HT_BIND;HT_OPTION_GUARD;option_INJ;option_DISTINCT] THEN
  MESON_TAC[HT_OPAQUE_NODE]);;
