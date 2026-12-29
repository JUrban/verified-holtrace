(* Executable equations for the signature side conditions. An encoded
   application is an arrow with the one excluded leaf as domain. *)
needs "../proof/type_context.ml";;

let ht_tail_shape = new_recursive_definition num_RECURSION
 `(ht_tail_shape 0 b <=> b = Bool) /\
  (ht_tail_shape (SUC n) b <=>
     b = Fun (domain b) (codomain b) /\ ~(domain b = Ind) /\
     ht_tail_shape n (codomain b))`;;

let HT_OK_ARGS = prove
 (`!sigty xs. (!t. MEM t xs ==> ht_type_ok sigty t) ==>
      ht_type_ok sigty (ht_tyargs xs) /\ ht_tail_shape (LENGTH xs) (ht_tyargs xs)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM;ht_tyargs;LENGTH;ht_tail_shape;ht_type_ok_RULES;domain;codomain] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ht_type_ok sigty h /\ (!u. MEM u t ==> ht_type_ok sigty u)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> MP_TAC (MATCH_MP h (ASSUME `!u. MEM u t ==> ht_type_ok sigty u`))) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ht_type_ok_RULES] THEN ASM_MESON_TAC[HT_NO_IND]);;

let HT_SHAPE_ARGS = prove
 (`!sigty n b. ht_type_ok sigty b /\ ht_tail_shape n b
       ==> ?xs. LENGTH xs = n /\ b = ht_tyargs xs /\ (!t. MEM t xs ==> ht_type_ok sigty t)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ht_tail_shape] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `[]:type list` THEN ASM_REWRITE_TAC[LENGTH;MEM;ht_tyargs];
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ht_type_ok sigty (domain b) /\ ht_type_ok sigty (codomain b)`
      STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC HT_TYPE_OK_PARTS THEN ASM_MESON_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `codomain b`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `xs:type list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS (domain b) xs` THEN REWRITE_TAC[LENGTH;ht_tyargs;MEM] THEN
    ASM_MESON_TAC[]]);;

let HT_OK_STAMP = prove
 (`!sigty k. ht_type_ok sigty (ht_stamp k)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ht_stamp;ht_type_ok_RULES]);;

let HT_OK_MARK = prove
 (`!sigty b. ht_type_ok sigty (Fun Ind b) <=>
     ht_type_ok sigty b /\
     ?k n. sigty k n /\ b = Fun (ht_stamp k) (codomain b) /\ ht_tail_shape n (codomain b)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[ht_type_ok_CASES]) THEN
    REWRITE_TAC[ht_tyapp;type_DISTINCT;type_INJ;HT_NO_IND] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL [MESON_TAC[HT_NO_IND];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `xs:type list`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
    REWRITE_TAC[codomain] THEN
    ASM_MESON_TAC[HT_OK_ARGS;HT_OK_STAMP;
      el 2 (CONJUNCTS (SPEC `sigty:num->num->bool` ht_type_ok_RULES))];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `ht_type_ok sigty (codomain b)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`sigty:num->num->bool`;`ht_stamp k`;`codomain b`] HT_TYPE_OK_FUN) THEN
      REWRITE_TAC[HT_OK_STAMP] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL [`sigty:num->num->bool`;`n:num`;`codomain b`] HT_SHAPE_ARGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `xs:type list` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`sigty:num->num->bool`;`k:num`;`xs:type list`] HT_TYPE_OK_APP) THEN
    ASM_REWRITE_TAC[ht_tyapp] THEN ASM_MESON_TAC[]]);;

let HT_TYPE_OK_EVAL = prove
 (`!ds a b. ht_type_ok (ht_arity ds) (Fun a b) <=>
     ht_type_ok (ht_arity ds) b /\
     (if a = Ind then EX (\q. b = Fun (ht_stamp (FST q)) (codomain b) /\
                                ht_tail_shape (SND q) (codomain b))
                          (MAP SND (ht_operators ds))
      else ht_type_ok (ht_arity ds) a)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[HT_OK_MARK;GSYM EX_MEM;EXISTS_PAIR_THM;FST;SND] THEN
    REWRITE_TAC[ht_arity] THEN MESON_TAC[];
    ASM_MESON_TAC[HT_TYPE_OK_PARTS;HT_TYPE_OK_FUN]]);;

let HT_LANGUAGE_SCOPE = prove
 (`(!ds c cs ty. ht_in_language ds (Var (CONS c cs) ty) <=>
      ht_type_ok (ht_arity ds) ty /\
      (c = HD "v" \/ c = HD "c" /\ ht_symbol_instance ds cs ty)) /\
   (!ds c cs ty b. ht_in_language ds (Abs (CONS c cs) ty b) <=>
      ht_type_ok (ht_arity ds) ty /\ c = HD "v" /\ ht_in_language ds b)`,
  REWRITE_TAC[ht_in_language;ht_user;ht_const;CONS_11] THEN MESON_TAC[]);;

needs "../proof/compute.ml";;

let HT_STAMP_EVAL = prove
 (`!n. ht_stamp n = if n = 0 then Bool else Fun Bool (ht_stamp (n-1))`,
  INDUCT_TAC THEN REWRITE_TAC[ht_stamp;NOT_SUC;ARITH_RULE `SUC n - 1 = n`]);;

let HT_TAIL_EVAL = prove
 (`!n b. ht_tail_shape n b <=>
    if n = 0 then b = Bool
    else b = Fun (domain b) (codomain b) /\ ~(domain b = Ind) /\
         ht_tail_shape (n-1) (codomain b)`,
  INDUCT_TAC THEN REWRITE_TAC[ht_tail_shape;NOT_SUC;ARITH_RULE `SUC n - 1 = n`]);;

let ht_language_compute extra =
  let cs = ht_pure_compset() in
  Compute.add_thms
   (extra @
   [HT_LANGUAGE_SCOPE;el 1 (CONJUNCTS ht_in_language);
    el 2 (CONJUNCTS ht_in_language);el 3 (CONJUNCTS ht_in_language);
    HT_TYPE_OK_EVAL;HT_NO_IND;el 0 (CONJUNCTS (SPEC_ALL ht_type_ok_RULES));
    el 1 (CONJUNCTS (SPEC_ALL ht_type_ok_RULES));
    ht_tyops;ht_schemes;ht_operators;ht_symbols;ht_arity;
    ht_tyvars;ht_tmvars;ht_symbol_instance;ht_instance_of;ht_bindings;
    ht_can_declare;ht_signature;ht_operator_fresh;ht_symbol_fresh;
    ht_parameters;ht_ordered_names;ht_earlier;ht_sealed;GSYM HT_SEALED_RHS;
    ht_user_var;ht_user;ht_const;ht_tyapp;ht_tyargs;HT_TAIL_EVAL;HT_STAMP_EVAL]) cs;
  Compute.WEAK_CBV_CONV cs;;
