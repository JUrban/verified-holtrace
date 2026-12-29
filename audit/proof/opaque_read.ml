(* The new declaration refers to a pre-existing, typed equation whose
   left side is a user variable. The new name never scopes over the RHS. *)
needs "../proof/opaque_scope.ml";;

let HT_USER_VAR = prove
 (`!s ty. ht_user_var (Var s ty) <=> ?x. s = ht_user x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_user_var;ht_var;ht_bind;ht_user;option_INJ;
    NOT_CONS_NIL;HD;CONS_11] THEN MESON_TAC[]);;

let ht_sealed = new_recursive_definition term_RECURSION
 `(ht_sealed (Var s ty) vs <=>
     ht_user_var (Var s ty) ==> MEM (Var s ty) vs) /\
  (ht_sealed (Equal ty) vs <=> T) /\
  (ht_sealed (Select ty) vs <=> T) /\
  (ht_sealed (Comb f x) vs <=> ht_sealed f vs /\ ht_sealed x vs) /\
  (ht_sealed (Abs s ty b) vs <=> ht_sealed b (CONS (Var s ty) vs))`;;

let HT_SEALED = prove
 (`!tm vs. ht_sealed tm vs <=>
      !x ty. VFREE_IN (Var (ht_user x) ty) tm ==> MEM (Var (ht_user x) ty) vs`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_sealed;HT_USER_VAR;VFREE_IN;term_DISTINCT;MEM] THEN
  REPEAT CONJ_TAC THEN REPEAT (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN MESON_TAC[term_INJ]);;

let HT_SEALED_RHS = prove
 (`!tm. ht_sealed tm [] <=> ht_closed_rhs tm`,
  REWRITE_TAC[HT_SEALED;MEM;ht_closed_rhs]);;

let ht_read_intro = new_recursive_definition list_RECURSION
 `(ht_read_intro env tms [] = NONE) /\
  (ht_read_intro env tms (CONS tag args) =
     if tag = 67 then
       ht_bind (ht_read_index (LENGTH tms) args) (\q.
       ht_bind (ht_symbol (SND q)) (\name.
       ht_bind (ht_dest_eq (EL (FST q) tms)) (\(l,r).
         if l = Var (ht_user name) (typeof r) /\ ht_fresh env name /\
            ht_sealed r [] /\ ALL (\x. MEM x (ht_tyvars (typeof r))) (ht_tmvars r)
         then SOME(name,r) else NONE)))
     else NONE)`;;

let HT_SCOPE_EQUATION = prove
 (`!env tms i l r.
    ALL ht_wt tms /\ ALL (ht_in_scope env) tms /\ i < LENGTH tms /\ EL i tms = (l === r)
    ==> ht_wt r /\ ht_in_scope env r`,
  REWRITE_TAC[GSYM ALL_EL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (MP_TAC o SPEC `i:num`)) THEN
  ASM_REWRITE_TAC[equation;ht_in_scope;ht_wt] THEN MESON_TAC[]);;

let HT_READ_INTRO = prove
 (`!env tms line name rhs.
    ALL ht_wt tms /\ ALL (ht_in_scope env) tms /\
    ht_read_intro env tms line = SOME(name,rhs) ==>
    ht_intro env name rhs`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_read_intro;HT_BIND;HT_READ_INDEX;EXISTS_PAIR_THM;
    HT_OPTION_GUARD;HT_DEST_EQ;HT_SEALED_RHS;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_INDEX) THEN
  REPEAT (FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  ASM_REWRITE_TAC[ht_intro] THEN MATCH_MP_TAC HT_SCOPE_EQUATION THEN
  MAP_EVERY EXISTS_TAC [`tms:term list`;`p1:num`;`p1':term`] THEN ASM_REWRITE_TAC[]);;
