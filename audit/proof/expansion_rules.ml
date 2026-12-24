(* The target calculus is Model's own inductive derivability relation.
   Only published sequents need named expansions. A transient conclusion
   of S or T can be compared on projections, for any fresh binder choice. *)
needs "../proof/expansion_deps.ml";;

let HT_DELTA_TYPEOF = prove
 (`!t env d. ht_values env d /\ ht_in_scope env t ==>
    typeof (ht_delta d t) = typeof t`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_delta;ht_in_scope;typeof] THEN
  REPEAT CONJ_TAC THENL [MESON_TAC[HT_VALUE_TYPE;ht_in_scope];MESON_TAC[];MESON_TAC[]]);;

let HT_DELTA_EQ = prove
 (`!env d l r. ht_values env d /\ ht_in_scope env l ==>
     ht_delta d (l === r) = (ht_delta d l === ht_delta d r)`,
  REWRITE_TAC[equation;ht_delta] THEN MESON_TAC[HT_DELTA_TYPEOF]);;

let HT_SCOPE_EQ = prove
 (`!env l r. ht_in_scope env (l === r) <=> ht_in_scope env l /\ ht_in_scope env r`,
  REWRITE_TAC[equation;ht_in_scope]);;

let ht_parents = new_definition
 `ht_parents env d db <=>
    !i h p. ht_get db i h p ==>
      ht_in_scope env p /\ ALL (ht_in_scope env) h /\ ht_expanded d h p`;;

let HT_PARENT_EQ = prove
 (`!env d db i h l r. ht_values env d /\ ht_parents env d db /\ ht_get db i h (l === r) ==>
    ht_in_scope env l /\ ht_in_scope env r /\ ALL (ht_in_scope env) h /\
    ?a. (a |- ht_delta d l === ht_delta d r) /\ ht_deps d a h`,
  REWRITE_TAC[ht_parents;ht_expanded] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`h:term list`;`l === r`]) THEN
  ASM_REWRITE_TAC[HT_SCOPE_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `a:term list` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`env:(string#term)list`;`d:term->term`;`l:term`;`r:term`] HT_DELTA_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let HT_PARENT = prove
 (`!env d db i h p. ht_parents env d db /\ ht_get db i h p ==>
    ht_in_scope env p /\ ALL (ht_in_scope env) h /\
    ?a. (a |- ht_delta d p) /\ ht_deps d a h`,
  REWRITE_TAC[ht_parents;ht_expanded] THEN MESON_TAC[]);;

let HT_DELTA_WELL = prove
 (`!env d t. ht_values env d /\ ht_in_scope env t /\ welltyped t ==>
    welltyped (ht_delta d t)`,
  MESON_TAC[HT_DELTA_TYPE;HT_WT]);;

let HT_EXPAND_RULE = prove
 (`!env d a h p. ht_values env d /\ ht_in_scope env p /\ ht_deps d a h /\
    (a |- ht_delta d p) ==> ht_lifted d h p`,
  MESON_TAC[HT_EXPANDED_LIFT]);;

let ht_expand_step_spec =
 `!r env d db h p.
    ht_expands env d /\ ht_legal env r /\ ht_parents env d db /\
    ht_step r db h p ==> ht_lifted d h p`;;

let ht_exp_case v =
  let r,body = dest_forall ht_expand_step_spec in
  list_mk_forall(frees v,vsubst [v,r] body);;

let ht_exp_intro =
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_step] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_expands] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_expands`));;

let ht_exp_env = `env:(string#term)list`;;
let ht_exp_d = `d:term->term`;;
let ht_exp_db = `db:(term list#term)list`;;

let ht_exp_finish a =
  MATCH_MP_TAC HT_EXPAND_RULE THEN MAP_EVERY EXISTS_TAC [ht_exp_env;a] THEN
  ASM_REWRITE_TAC[HT_DEPS_NIL;HT_SCOPE_EQ];;

let ht_exp_legal =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_legal;ht_arguments;ht_named_permitted;ALL] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_legal`));;

let ht_exp_eq l r =
  MP_TAC(SPECL [ht_exp_env;ht_exp_d;l;r] HT_DELTA_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_in_scope];DISCH_THEN SUBST1_TAC];;

let ht_exp_refl = ht_exp_case `HRefl t`;;

let HT_EXPAND_REFL = prove
 (ht_exp_refl,
  ht_exp_intro THEN ht_exp_legal THEN ASM_REWRITE_TAC[] THEN
  ht_exp_finish `[]:term list` THEN ht_exp_eq `t:term` `t:term` THEN
  MATCH_MP_TAC (CONJUNCT1 prove_RULES) THEN ASM_MESON_TAC[HT_DELTA_WELL]);;

let HT_EXPAND_ASSUME = prove
 ((ht_exp_case `HAssume t`),
  ht_exp_intro THEN ht_exp_legal THEN ASM_REWRITE_TAC[] THEN
  ht_exp_finish `[ht_delta d t]` THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_deps;MEM] THEN ASM_MESON_TAC[HT_REPRESENTS_DELTA];
    MATCH_MP_TAC (el 5 (CONJUNCTS prove_RULES)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM HT_HAS_TYPE]) THEN
    REWRITE_TAC[GSYM HT_HAS_TYPE] THEN ASM_MESON_TAC[HT_DELTA_TYPE]]);;

let HT_EXPAND_BETA = prove
 ((ht_exp_case `HBeta t`),
  ht_exp_intro THEN ht_exp_legal THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `t:term`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_in_scope] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_in_scope`)) THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `x:string`)) THEN
  ht_exp_finish `[]:term list` THEN
  MP_TAC(SPECL [ht_exp_env;ht_exp_d;`Comb (Abs (ht_user x') ty b) (Var (ht_user x') ty)`;`b:term`] HT_DELTA_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_values] o
       check (fun h -> fst(strip_comb(concl h)) = `ht_values`)) THEN
  ASM_REWRITE_TAC[ht_delta] THEN MATCH_MP_TAC (el 4 (CONJUNCTS prove_RULES)) THEN
  ASM_MESON_TAC[HT_DELTA_WELL]);;

let ht_exp_parent index eq a =
  FIRST_ASSUM (fun h ->
    let (f,argv) = strip_comb(concl h) in
    if f <> `ht_get` || el 1 argv <> index then failwith "parent" else
    let args = [ht_exp_env;ht_exp_d;ht_exp_db;index;el 2 argv] in
    let p = el 3 argv in
    let th = if eq then SPECL (args @ snd(strip_comb p)) HT_PARENT_EQ
             else SPECL (args @ [p]) HT_PARENT in
    let take = CONJUNCTS_THEN2 ASSUME_TAC in
    let witness = take (X_CHOOSE_THEN a STRIP_ASSUME_TAC) in
    MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];
      DISCH_THEN(if eq then take (take witness) else take witness)]);;

let ht_exp_two first second =
  ht_exp_parent `i:num` first `a':term list` THEN
  ht_exp_parent `j:num` second `b':term list` THEN
  ASM_REWRITE_TAC[] THEN ht_exp_finish `TERM_UNION a' b'` THEN
  REPEAT CONJ_TAC;;

let HT_EXPAND_TRANS = prove
 ((ht_exp_case `HTrans i j`),
  ht_exp_intro THEN ht_exp_two true true THENL
   [ASM_MESON_TAC[HT_DEPS_UNION];ALL_TAC] THEN
  ht_exp_eq `l:term` `r:term` THEN
  MATCH_MP_TAC (el 1 (CONJUNCTS prove_RULES)) THEN
  MAP_EVERY EXISTS_TAC [`ht_delta d u`;`ht_delta d v`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_DELTA_ACONV]);;

let HT_EXPAND_COMB = prove
 ((ht_exp_case `HComb i j`),
  ht_exp_intro THEN ht_exp_two true true THENL
   [ASM_REWRITE_TAC[ht_in_scope];ASM_REWRITE_TAC[ht_in_scope];
    ASM_MESON_TAC[HT_DEPS_UNION];ALL_TAC] THEN
  ht_exp_eq `Comb f x` `Comb g y` THEN
  REWRITE_TAC[ht_delta] THEN MATCH_MP_TAC (el 2 (CONJUNCTS prove_RULES)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [ht_exp_env;ht_exp_d;`Comb f x`] HT_DELTA_WELL) THEN
  ASM_REWRITE_TAC[ht_in_scope;ht_delta]);;

let HT_EXPAND_ABS = prove
 ((ht_exp_case `HAbs t i`),
  ht_exp_intro THEN ht_exp_legal THEN ht_exp_parent `i:num` true `a:term list` THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) && lhs(concl h) = `t:term`)) THEN
  FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [HT_USER_VAR]) THEN
  ASM_REWRITE_TAC[] THEN ht_exp_finish `a:term list` THEN
  ASM_REWRITE_TAC[ht_in_scope] THEN ht_exp_eq `Abs x ty l` `Abs x ty r` THEN
  REWRITE_TAC[ht_delta] THEN MATCH_MP_TAC (el 3 (CONJUNCTS prove_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_DEPS_ABS THEN
  MAP_EVERY EXISTS_TAC [ht_exp_env;ht_exp_d;`h:term list`] THEN ASM_REWRITE_TAC[]);;

let HT_EXPAND_EQMP = prove
 ((ht_exp_case `HEqmp i j`),
  ht_exp_intro THEN ht_exp_two true false THENL
   [ASM_MESON_TAC[HT_DEPS_UNION];ALL_TAC] THEN
  MATCH_MP_TAC (el 6 (CONJUNCTS prove_RULES)) THEN
  MAP_EVERY EXISTS_TAC [`ht_delta d l`;`ht_delta d m`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_DELTA_ACONV]);;

let HT_EXPAND_DEDUCT = prove
 ((ht_exp_case `HDeduct i j`),
  ht_exp_intro THEN ht_exp_parent `i:num` false `a':term list` THEN
  ht_exp_parent `j:num` false `b':term list` THEN ASM_REWRITE_TAC[] THEN
  ht_exp_finish `TERM_UNION (FILTER ((~) o ACONV (ht_delta d r)) a')
      (FILTER ((~) o ACONV (ht_delta d l)) b')` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_DEPS_UNION THEN CONJ_TAC THEN MATCH_MP_TAC HT_DEPS_DELETE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_REPRESENTS_DELTA THEN
    EXISTS_TAC ht_exp_env THEN ASM_REWRITE_TAC[];
    ht_exp_eq `l:term` `r:term` THEN MATCH_MP_TAC (el 7 (CONJUNCTS prove_RULES)) THEN
    ASM_REWRITE_TAC[]]);;

let HT_EXPAND_INST = prove
 ((ht_exp_case `HInst i il`),
  ht_exp_intro THEN ht_exp_parent `i:num` false `a':term list` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SUB_OK) THEN
  ASM_REWRITE_TAC[ht_lifted] THEN
  MAP_EVERY EXISTS_TAC [`MAP (VSUBST (ht_dsub d il)) a'`;`VSUBST (ht_dsub d il) (ht_delta d l)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (el 9 (CONJUNCTS prove_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [ht_exp_env;ht_exp_d;`il:(term#term)list`] HT_SUB_TYPED) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_DEPS_MAP THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HT_REPRESENTS_SUBST THEN EXISTS_TAC ht_exp_env THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HT_REPRESENTS_SUBST THEN EXISTS_TAC ht_exp_env THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_REPRESENTS_DELTA THEN EXISTS_TAC ht_exp_env THEN ASM_REWRITE_TAC[]]);;

let HT_EXPAND_TYPE = prove
 ((ht_exp_case `HType i tys`),
  ht_exp_intro THEN ht_exp_parent `i:num` false `a':term list` THEN
  ASM_REWRITE_TAC[ht_lifted] THEN
  MAP_EVERY EXISTS_TAC [`MAP (INST tys) a'`;`INST tys (ht_delta d l)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (el 8 (CONJUNCTS prove_RULES)) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_DEPS_MAP THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HT_REPRESENTS_INST THEN EXISTS_TAC ht_exp_env THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HT_REPRESENTS_INST THEN EXISTS_TAC ht_exp_env THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_REPRESENTS_DELTA THEN EXISTS_TAC ht_exp_env THEN ASM_REWRITE_TAC[]]);;

let HT_EXPAND_STEP = prove
 (ht_expand_step_spec,
  MATCH_MP_TAC ht_rule_INDUCT THEN
  REWRITE_TAC[HT_EXPAND_REFL;HT_EXPAND_ASSUME;HT_EXPAND_BETA;HT_EXPAND_TRANS;
    HT_EXPAND_COMB;HT_EXPAND_ABS;HT_EXPAND_EQMP;HT_EXPAND_DEDUCT;
    HT_EXPAND_INST;HT_EXPAND_TYPE]);;
