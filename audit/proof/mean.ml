(* The interpretations of checked terms depend only on the signature
   they were checked against and their own type variables. *)
needs "../proof/interpretation.ml";;

let HT_MEAN_TYPED = prove
 (`!(u:ht_cosmos) ops c rho sigty syms t a.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_plain_good sigty syms t a ==>
    ht_mean u ops c rho t IN ht_domain u (ht_sortof ops rho a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_valuations (u:ht_cosmos) ops c`;
    `sigty:num->num->bool`;`syms:string->ht_plain_type->bool`;`t:ht_plain_tm`;
    `a:ht_plain_type`] HT_SORTED_GOOD) THEN
  ASM_SIMP_TAC[HT_VALUATIONS_FAMILY;ht_sorted] THEN
  DISCH_THEN (MP_TAC o SPECL [`ht_domain (u:ht_cosmos) o ht_sortof ops rho`;
    `ht_defaults (u:ht_cosmos) ops c rho`] o CONJUNCT2) THEN
  REWRITE_TAC[ht_valuations;ht_mean;o_THM] THEN ASM_MESON_TAC[HT_DEFAULTS]);;

let HT_EVAL_DEPENDENCE = prove
 (`!(u:ht_cosmos) sigty syms p d d'.
    (!a. ht_plain_ok sigty a /\ (!x. MEM x (ht_plain_vars a) ==> p x)
         ==> d a = d' a) ==>
    !t v w. ht_plain_language sigty syms t /\
        (!x. MEM x (ht_ptmvars t) ==> p x) /\
        (!n a. ht_plain_language sigty syms (HVarM n a) /\
               (!x. MEM x (ht_plain_vars a) ==> p x) ==> v (n,a) = w (n,a))
    ==> ht_veval u d v [] (ht_plain_view t) = ht_veval u d' w [] (ht_plain_view t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_plain_language;ht_ptmvars;MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_plain_view;GSYM ht_plain_abs;ht_veval] THENL
   [MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    SIMP_TAC[HT_VEVAL_ABS;HT_VSCOPE_PLAIN] THEN REPEAT STRIP_TAC THEN
    BINOP_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[VALMOD] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]]]);;

let HT_MEAN_DEPENDENCE = prove
 (`!(u:ht_cosmos) sigty syms ops ops' c c' rho tau t.
    (!k n. sigty k n ==> ops k = ops' k) /\
    (!n a. syms n a ==> c n = c' n) /\
    ht_plain_language sigty syms t /\
    (!x. MEM x (ht_ptmvars t) ==> rho x = tau x)
    ==> ht_mean u ops c rho t = ht_mean u ops' c' tau t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. ht_plain_ok sigty a /\
    (!x. MEM x (ht_plain_vars a) ==> rho x = tau x)
    ==> ht_sortof (ops:num->(A ht_sort)list->A->bool) rho a = ht_sortof ops' tau a` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS
      `ht_sortof (ops:num->(A ht_sort)list->A->bool) tau a` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL HT_SORT_DEPENDENCE)];
      MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP] HT_SORT_PRESERVE) THEN
      EXISTS_TAC `sigty:num->num->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ht_mean] THEN
  MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP]
   (SPECL [`u:ht_cosmos`;`sigty:num->num->bool`;`syms:string->ht_plain_type->bool`;
      `\x:string. (rho:string->A ht_sort) x = tau x`] HT_EVAL_DEPENDENCE)) THEN
  ASM_REWRITE_TAC[o_THM;ht_defaults;FST;SND;ht_plain_language] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) ASSUME_TAC) THENL
   [FIRST_X_ASSUM (CHOOSE_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[HT_WORLD_NAME_OTHER];
    FIRST_X_ASSUM (X_CHOOSE_THEN `n':string` (X_CHOOSE_THEN `pat:ht_plain_type`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[HT_WORLD_NAME] THEN ASM_MESON_TAC[]]);;

let HT_TYPE_SUPPORT = prove
 (`!t b. ht_plain_has_type t b ==>
    !x. MEM x (ht_plain_vars b) ==> MEM x (ht_ptmvars t)`,
  MATCH_MP_TAC ht_plain_has_type_INDUCT THEN
  REWRITE_TAC[ht_plain_vars;ht_ptmvars;MEM_APPEND;MEM] THEN MESON_TAC[]);;

let HT_TYPE_ALLOWED = prove
 (`!sigty syms t b. ht_plain_has_type t b ==>
    ht_plain_language sigty syms t ==> ht_plain_ok sigty b`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_plain_has_type_INDUCT THEN
  REWRITE_TAC[ht_plain_language] THEN REPEAT CONJ_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_plain_ok_RULES] THEN
  SUBGOAL_THEN `ht_plain_ok sigty (HFunT a b)` MP_TAC THENL
   [ASM_MESON_TAC[]; GEN_REWRITE_TAC LAND_CONV [ht_plain_ok_CASES] THEN
    REWRITE_TAC[distinctness "ht_plain_type";injectivity "ht_plain_type"] THEN MESON_TAC[]]);;

(* Factor a family of values through its possibly non-injective index.
   Unconstrained indices receive a well-typed default. *)
let HT_FACTOR = prove
 (`!(idx:B->C) (value:B->A) accept fallback.
    (!x y. idx x = idx y ==> value x = value y) /\
    (!x. accept (idx x) (value x)) /\ (!s. accept s (fallback s))
    ==> ?f. (!s. accept s (f s)) /\ (!x. f (idx x) = value x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\s:C. if ?x:B. idx x = s then (value:B->A) (@x. idx x = s)
                     else fallback s` THEN
  BETA_TAC THEN CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN TRY (FIRST_X_ASSUM (MP_TAC o SELECT_RULE)) THEN
  ASM_MESON_TAC[]);;

let HT_DEFINE_VALUE = prove
 (`!(u:ht_cosmos) ops c es t b.
     ht_universe_ok u /\ ht_sort_values u c /\ ht_pgood es t b /\
     ALL (\x. MEM x (ht_plain_vars b)) (ht_ptmvars t)
     ==> ?f. (!s. f s IN ht_domain u s) /\
             (!rho. f (ht_sortof ops rho b) = ht_mean u ops c rho t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM;ht_pgood] THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL
    [`\rho. ht_sortof (ops:num->(A ht_sort)list->A->bool) rho b`;
     `\rho. ht_mean (u:ht_cosmos) ops c rho t`;
     `\s z. z IN ht_domain (u:ht_cosmos) s`;`ht_pick (u:ht_cosmos)`] HT_FACTOR)) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 (SPEC_ALL HT_SORT_DEPENDENCE)] THEN
    DISCH_TAC THEN MATCH_MP_TAC (SPECL [`u:ht_cosmos`;`ht_parity es`;`ht_psymbol es`] HT_MEAN_DEPENDENCE) THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_plain_good]) THEN ASM_MESON_TAC[];
    GEN_TAC THEN MATCH_MP_TAC HT_MEAN_TYPED THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[HT_PICK]]);;

let HT_MAP_AGREE = prove
 (`!(f:B->A) g l. MAP f l = MAP g l ==> !x. MEM x l ==> f x = g x`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;MAP;CONS_11] THEN ASM_MESON_TAC[]);;

let ht_pred_domain = new_definition
 `ht_pred_domain (u:ht_cosmos) ops c b p rho =
   ht_usubset u (ht_domain u (ht_sortof ops rho b)) (ht_mean u ops c rho p)`;;

let HT_PRED_DOMAIN_DEPENDENCE = prove
 (`!(u:ht_cosmos) ops c es p b vs rho tau.
    ht_pgood es p (HFunT b HBoolT) /\
    ALL (\v. MEM v vs) (ht_ptmvars p) /\ MAP rho vs = MAP tau vs ==>
    ht_pred_domain u ops c b p rho = ht_pred_domain u ops c b p tau`,
  REWRITE_TAC[ht_pred_domain;ht_pgood;ht_plain_good;GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[CONJUNCT1 (SPEC_ALL HT_SORT_DEPENDENCE)] THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP HT_TYPE_SUPPORT) THEN
    REWRITE_TAC[ht_plain_vars;MEM_APPEND;MEM] THEN ASM_MESON_TAC[HT_MAP_AGREE];
    MATCH_MP_TAC (SPECL [`u:ht_cosmos`;`ht_parity es`;`ht_psymbol es`] HT_MEAN_DEPENDENCE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_MAP_AGREE]]);;

let HT_PRED_DOMAIN_SMALL = prove
 (`!(u:ht_cosmos) ops c axioms es n k a r vs b p.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_models u (ht_valuations u ops c) axioms es /\
    ht_pupdate axioms es (HPSubset n k a r vs b p) ==>
    !rho. ht_usmall u (ht_pred_domain u ops c b p rho)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP HT_MODEL_WITNESS))) THEN
  DISCH_TAC THEN GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL
   [`ht_domain (u:ht_cosmos) o ht_sortof ops rho`;`ht_defaults (u:ht_cosmos) ops c rho`]) THEN
  REWRITE_TAC[ht_pred_domain;ht_mean;o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ht_valuations] THEN ASM_MESON_TAC[HT_DEFAULTS]);;

let HT_DEFINE_OPERATOR = prove
 (`!(u:ht_cosmos) ops c axioms es n k a r vs b p.
    ht_universe_ok u /\ ht_sort_values u c /\ ht_models u (ht_valuations u ops c) axioms es /\
    ht_pupdate axioms es (HPSubset n k a r vs b p) ==>
    ?f. (!s. ht_usmall u (f s)) /\
        (!rho. f (MAP rho vs) = ht_pred_domain u ops c b p rho)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ASSUME_TAC (MATCH_MP HT_PRED_DOMAIN_SMALL th) THEN STRIP_ASSUME_TAC th) THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL
    [`\rho:string->A ht_sort. MAP rho vs`;
     `ht_pred_domain (u:ht_cosmos) ops c b p`;
     `\s:(A ht_sort)list. \z. ht_usmall (u:ht_cosmos) z`;
     `\s:(A ht_sort)list. ht_ubool (u:ht_cosmos)`] HT_FACTOR)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_PRED_DOMAIN_DEPENDENCE THEN
    MAP_EVERY EXISTS_TAC [`es:ht_plain_entry list`;`vs:string list`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_pupdate]) THEN ASM_MESON_TAC[];
    FIRST_ASSUM (fun th -> ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2
      (REWRITE_RULE[ht_universe_ok] th)))))]);;
