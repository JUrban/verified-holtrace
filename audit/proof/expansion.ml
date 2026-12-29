(* Expand only tagged constants. User variables keep their original
   names, so this translation preserves the named beta redex shape. *)
needs "../proof/expansion_types.ml";;

let ht_delta = new_recursive_definition term_RECURSION
 `(ht_delta d (Var x ty) = d (Var x ty)) /\
  (ht_delta d (Equal ty) = Equal ty) /\
  (ht_delta d (Select ty) = Select ty) /\
  (ht_delta d (Comb f a) = Comb (ht_delta d f) (ht_delta d a)) /\
  (ht_delta d (Abs x ty b) = Abs x ty (ht_delta d b))`;;

let ht_values = new_definition
 `ht_values env d <=>
    (!x ty. d (Var (ht_user x) ty) = Var (ht_user x) ty) /\
    (!name ty. ht_specializes env name ty ==>
       d (Var (ht_const name) ty) has_type ty /\ ht_scoped (d (Var (ht_const name) ty)) [])`;;

let ht_expands = new_definition
 `ht_expands env d <=>
    ht_values env d /\
    (!name rhs sub. ht_origin env name = SOME rhs ==>
       ht_localize (d (Var (ht_const name) (TYPE_SUBST sub (typeof rhs)))) [] =
       ht_linst sub (ht_localize (ht_delta d rhs) []))`;;

let ht_dimage = new_definition
 `ht_dimage d v = ht_localize (d v) []`;;

let HT_SCOPE_FREE = prove
 (`!t env x ty. ht_in_scope env t /\ VFREE_IN (Var x ty) t ==>
    (?s. x = ht_user s) \/ (?c. x = ht_const c /\ ht_specializes env c ty)`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_scope;VFREE_IN;term_INJ;term_DISTINCT] THEN REPEAT CONJ_TAC THEN MESON_TAC[]);;


let HT_VALUE_TYPE = prove
 (`!env d x ty. ht_values env d /\ ht_in_scope env (Var x ty) ==>
    ht_wt (d (Var x ty)) /\ typeof (d (Var x ty)) = ty`,
  REWRITE_TAC[ht_values;ht_in_scope;GSYM HT_HAS_TYPE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_wt;typeof] THEN ASM_MESON_TAC[]);;

let HT_DELTA_TYPE = prove
 (`!t env d. ht_values env d /\ ht_in_scope env t /\ ht_wt t ==>
    ht_wt (ht_delta d t) /\ typeof (ht_delta d t) = typeof t`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_scope;ht_wt;ht_delta;typeof] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[HT_VALUE_TYPE;ht_in_scope];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[];
    MESON_TAC[]]);;

let HT_VALUE_FREE = prove
 (`!env d x ty y u.
    ht_values env d /\ ht_in_scope env (Var x ty) /\ VFREE_IN (Var y u) (d (Var x ty)) ==>
    Var y u = Var x ty /\ (?s. y = ht_user s)`,
  REWRITE_TAC[ht_values;ht_in_scope;HT_CLOSED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_eq o concl)) THENL
   [FIRST_X_ASSUM (fun h -> MP_TAC (GEN_REWRITE_RULE I [VFREE_IN]
       (REWRITE_RULE[ASSUME `!x ty. d (Var (ht_user x) ty) = Var (ht_user x) ty`] h))) THEN
    REWRITE_TAC[term_INJ] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

let HT_DELTA_FREE = prove
 (`!t env d y u. ht_values env d /\ ht_in_scope env t /\ VFREE_IN (Var y u) (ht_delta d t) ==>
    VFREE_IN (Var y u) t /\ (?s. y = ht_user s)`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_scope;VFREE_IN;term_DISTINCT;ht_delta] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[HT_VALUE_FREE;ht_in_scope]);;

let HT_DELTA_CLOSED = prove
 (`!env d rhs. ht_values env d /\ ht_in_scope env rhs /\ ht_closed_rhs rhs ==>
    ht_scoped (ht_delta d rhs) []`,
  REWRITE_TAC[ht_closed_rhs;HT_CLOSED] THEN MESON_TAC[HT_DELTA_FREE]);;

let HT_DELTA_BIND = prove
 (`!t env d x ty. ht_values env d /\ ht_in_scope env t ==>
    ht_close (Var (ht_user x) ty) 0 (ht_lreplace (ht_dimage d) (ht_localize t [])) =
    ht_lreplace (ht_dimage d) (ht_close (Var (ht_user x) ty) 0 (ht_localize t []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_REPLACE_CLOSE THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_values]) THEN ASM_REWRITE_TAC[ht_dimage;ht_localize;ht_find_ref];
    ALL_TAC] THEN
  X_GEN_TAC `u:term` THEN STRIP_TAC THEN
  FIRST_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC) o MATCH_MP HT_LOCAL_VAR_ONLY) THEN
  REWRITE_TAC[ht_dimage;HT_LOCAL_FREE;MEM] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_LOCAL_FREE;MEM]) THEN
  ASM_MESON_TAC[HT_VALUE_FREE;HT_SCOPE_FREE;ht_in_scope]);;

let HT_DELTA_LOCAL = prove
 (`!t env d. ht_values env d /\ ht_in_scope env t ==>
    ht_localize (ht_delta d t) [] = ht_lreplace (ht_dimage d) (ht_localize t [])`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_delta;ht_in_scope;HT_LOCAL_BIND;ht_lreplace] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_localize;ht_find_ref;ht_lreplace;ht_lreplace_ref;ht_dimage] THEN
  MESON_TAC[HT_DELTA_BIND]);;

let HT_DELTA_ACONV = prove
 (`!t u env d. ht_values env d /\ ht_in_scope env t /\ ht_in_scope env u /\
    ACONV t u ==> ACONV (ht_delta d t) (ht_delta d u)`,
  REWRITE_TAC[GSYM HT_LOCAL_ACONV] THEN MESON_TAC[HT_DELTA_LOCAL]);;

let HT_VALUE_INST = prove
 (`!env d x ty a. ht_expands env d /\ ht_in_scope env (Var x ty) ==>
    ht_dimage d (ht_vinst a (Var x ty)) = ht_linst a (ht_dimage d (Var x ty))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_expands;ht_in_scope;HT_SPECIALIZES;ht_dimage;ht_vinst] THEN
  STRIP_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_values]) THEN
    ASM_REWRITE_TAC[ht_localize;ht_find_ref;ht_linst;ht_inst_ref;ht_vinst];ALL_TAC] THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (fun h -> is_eq(concl h) && rhs(concl h) = `ty:type`)) THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `x:string`)) THEN
  FIRST_X_ASSUM (fun h -> let spec i = MP_TAC(SPECL [`c:string`;`rhs:term`;i] h) in
    spec `sub:(type#type)list` THEN spec `ht_tchain sub a`) THEN
  ASM_REWRITE_TAC[HT_TCHAIN] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[HT_TCHAIN_LOCAL]);;

let HT_REPLACE_INST = prove
 (`!t d a. (!v. ht_occurs t v ==>
              ht_dimage d (ht_vinst a v) = ht_linst a (ht_dimage d v)) ==>
    ht_lreplace (ht_dimage d) (ht_linst a t) =
    ht_linst a (ht_lreplace (ht_dimage d) t)`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_occurs;ht_linst;ht_lreplace;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN
    REWRITE_TAC[ht_inst_ref;ht_lreplace_ref;ht_linst;ht_local_ref_INJ;ht_local_ref_DISTINCT] THEN
    MESON_TAC[];MESON_TAC[]]);;

let HT_DELTA_INST = prove
 (`!env d t a. ht_expands env d /\ ht_in_scope env t ==>
    ht_lreplace (ht_dimage d) (ht_linst a (ht_localize t [])) =
    ht_linst a (ht_localize (ht_delta d t) [])`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> STRIP_ASSUME_TAC h THEN
    SUBST1_TAC(MATCH_MP HT_DELTA_LOCAL (CONJ (CONJUNCT1(REWRITE_RULE[ht_expands] (CONJUNCT1 h)))
      (CONJUNCT2 h)))) THEN
  MATCH_MP_TAC HT_REPLACE_INST THEN X_GEN_TAC `v:term` THEN DISCH_TAC THEN
  FIRST_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC) o MATCH_MP HT_LOCAL_VAR_ONLY) THEN
  MATCH_MP_TAC HT_VALUE_INST THEN EXISTS_TAC `env:(string#term)list` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_LOCAL_FREE;MEM]) THEN
  ASM_REWRITE_TAC[ht_in_scope] THEN ASM_MESON_TAC[HT_SCOPE_FREE]);;
