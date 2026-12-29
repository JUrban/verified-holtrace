(* A direct syntax, with one constructor for operator application.
   The first two operators with fixed positive indices are product
   and natural numbers. The nullary operator 0 represents ind. *)
needs "../proof/type_stamp.ml";;

let ht_plain_type_INDUCT,ht_plain_type_RECURSION = define_type
 "ht_plain_type = HBoolT | HVarT string | HFunT ht_plain_type ht_plain_type
                | HAppT num (ht_plain_type list)";;

let ht_encode_type = new_recursive_definition ht_plain_type_RECURSION
 `(ht_encode_type HBoolT = Bool) /\
  (!x. ht_encode_type (HVarT x) = Tyvar x) /\
  (!a b. ht_encode_type (HFunT a b) = Fun (ht_encode_type a) (ht_encode_type b)) /\
  (!k xs. ht_encode_type (HAppT k xs) = ht_tyapp k (ht_encode_types xs)) /\
  (ht_encode_types [] = []) /\
  (!x xs. ht_encode_types (CONS x xs) = CONS (ht_encode_type x) (ht_encode_types xs))`;;

let HT_ENCODE_TYPES = prove
 (`!xs. ht_encode_types xs = MAP ht_encode_type xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_encode_type;MAP]);;

let HT_ENCODE_NO_MARKER = prove
 (`!t. ~(ht_encode_type t = Ind)`,
  GEN_TAC THEN STRUCT_CASES_TAC (SPEC `t:ht_plain_type` (CONJUNCT1 (cases "ht_plain_type"))) THEN
  REWRITE_TAC[ht_encode_type;ht_tyapp;type_DISTINCT]);;

let HT_ENCODE_SEPARATE = prove
 (`(!a b k xs. ~(Fun (ht_encode_type a) b = ht_tyapp k xs)) /\
   (!a b k xs. ~(ht_tyapp k xs = Fun (ht_encode_type a) b)) /\
   (!k xs. ~(ht_tyapp k xs = Bool) /\ ~(Bool = ht_tyapp k xs)) /\
   (!x k xs. ~(ht_tyapp k xs = Tyvar x) /\ ~(Tyvar x = ht_tyapp k xs))`,
  REWRITE_TAC[ht_tyapp;type_DISTINCT;type_INJ] THEN MESON_TAC[HT_ENCODE_NO_MARKER]);;

let HT_ENCODE_UNIQUE = prove
 (`(!t u. ht_encode_type t = ht_encode_type u ==> t = u) /\
   (!ts us. ht_encode_types ts = ht_encode_types us ==> ts = us)`,
  MATCH_MP_TAC ht_plain_type_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (DISCH_TAC THEN GEN_TAC) THEN
  W(fun (_,goal) ->
    let y = rhs (if is_imp goal then snd(dest_imp goal) else goal) in
    STRUCT_CASES_TAC(SPEC y ((if type_of y = `:ht_plain_type` then CONJUNCT1 else CONJUNCT2)
                        (cases "ht_plain_type")))) THEN
  REWRITE_TAC[ht_encode_type;HT_ENCODE_SEPARATE;HT_TYAPP_INJ;type_DISTINCT;type_INJ;
              injectivity "ht_plain_type";CONS_11;NOT_CONS_NIL] THEN ASM_MESON_TAC[]);;

let HT_ENCODE_INJ = prove
 (`!t u. ht_encode_type t = ht_encode_type u <=> t = u`,
  MESON_TAC[CONJUNCT1 HT_ENCODE_UNIQUE]);;

let ht_plain_ok_RULES,ht_plain_ok_INDUCT,ht_plain_ok_CASES = new_inductive_definition
 `ht_plain_ok sigty HBoolT /\
  (!x. ht_plain_ok sigty (HVarT x)) /\
  (!a b. ht_plain_ok sigty a /\ ht_plain_ok sigty b ==> ht_plain_ok sigty (HFunT a b)) /\
  (!k xs. sigty k (LENGTH xs) /\ (!t. MEM t xs ==> ht_plain_ok sigty t)
          ==> ht_plain_ok sigty (HAppT k xs))`;;

let HT_ENCODE_FORMATION = prove
 (`!sigty t. ht_plain_ok sigty t ==> ht_type_ok sigty (ht_encode_type t)`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_ok_INDUCT THEN
  REWRITE_TAC[ht_encode_type;HT_ENCODE_TYPES;HT_TYPE_OK_APP;LENGTH_MAP;MEM_MAP] THEN
  MESON_TAC[ht_type_ok_RULES]);;

let HT_PLAIN_ARGS = prove
 (`!sigty xs. (!x. MEM x xs ==> ?u. ht_plain_ok sigty u /\ ht_encode_type u = x) ==>
    ?us. ALL (ht_plain_ok sigty) us /\ MAP ht_encode_type us = xs`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `[]:ht_plain_type list` THEN REWRITE_TAC[MAP;ALL];ALL_TAC] THEN
  REWRITE_TAC[MEM] THEN DISCH_TAC THEN
  FIRST_ASSUM (MP_TAC o SPEC `h:type`) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[];STRIP_TAC] THEN EXISTS_TAC `CONS u us:ht_plain_type list` THEN ASM_REWRITE_TAC[MAP;ALL]);;

let HT_ENCODE_RANGE = prove
 (`!sigty t. ht_type_ok sigty t ==> ?u. ht_plain_ok sigty u /\ ht_encode_type u = t`,
  GEN_TAC THEN MATCH_MP_TAC ht_type_ok_INDUCT THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `HBoolT` THEN REWRITE_TAC[ht_plain_ok_RULES;ht_encode_type];
    GEN_TAC THEN EXISTS_TAC `HVarT x` THEN REWRITE_TAC[ht_plain_ok_RULES;ht_encode_type];
    REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `HFunT u u'` THEN
    ASM_SIMP_TAC[ht_plain_ok_RULES;ht_encode_type];
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_PLAIN_ARGS) THEN
    EXISTS_TAC `HAppT k us` THEN ASM_REWRITE_TAC[ht_encode_type;HT_ENCODE_TYPES] THEN
    MATCH_MP_TAC (last (CONJUNCTS (SPEC `sigty:num->num->bool` ht_plain_ok_RULES))) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (MP_TAC o REWRITE_RULE[LENGTH_MAP] o AP_TERM `LENGTH:type list->num`) THEN
    ASM_MESON_TAC[]]);;

let HT_ENCODE_BIJECTION = prove
 (`!sigty t. ht_type_ok sigty t <=> ?!u. ht_plain_ok sigty u /\ ht_encode_type u = t`,
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[HT_ENCODE_FORMATION;HT_ENCODE_INJ;HT_ENCODE_RANGE]);;

let HT_ENCODE_OK = prove
 (`!sigty t. ht_type_ok sigty (ht_encode_type t) <=> ht_plain_ok sigty t`,
  MESON_TAC[HT_ENCODE_FORMATION;HT_ENCODE_INJ;HT_ENCODE_RANGE]);;

let ht_encode_sub = new_definition
 `ht_encode_sub sub =
    MAP (\p. ht_encode_type (FST p),Tyvar(SND p)) sub`;;

let ht_plain_subst = new_recursive_definition ht_plain_type_RECURSION
 `(!sub. ht_plain_subst sub HBoolT = HBoolT) /\
  (!sub x. ht_plain_subst sub (HVarT x) = REV_ASSOCD x sub (HVarT x)) /\
  (!sub a b. ht_plain_subst sub (HFunT a b) = HFunT (ht_plain_subst sub a) (ht_plain_subst sub b)) /\
  (!sub k xs. ht_plain_subst sub (HAppT k xs) = HAppT k (ht_plain_substs sub xs)) /\
  (!sub. ht_plain_substs sub [] = []) /\
  (!sub x xs. ht_plain_substs sub (CONS x xs) = CONS (ht_plain_subst sub x) (ht_plain_substs sub xs))`;;

let HT_ENCODE_LOOKUP = prove
 (`!sub x. ht_encode_type (REV_ASSOCD x sub (HVarT x)) =
           REV_ASSOCD (Tyvar x) (ht_encode_sub sub) (Tyvar x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_encode_sub;REV_ASSOCD;MAP;ht_encode_type] THEN
  STRUCT_CASES_TAC (ISPEC `h:ht_plain_type#string` (cases "prod")) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_encode_sub]) THEN
  REWRITE_TAC[FST;SND;REV_ASSOCD;type_INJ] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ENCODE_SUBSTITUTION = prove
 (`!sub.
    (!t. ht_encode_type (ht_plain_subst sub t) = TYPE_SUBST (ht_encode_sub sub) (ht_encode_type t)) /\
    (!ts. ht_encode_types (ht_plain_substs sub ts) =
          MAP (TYPE_SUBST (ht_encode_sub sub)) (ht_encode_types ts))`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_plain_subst;ht_encode_type;TYPE_SUBST;HT_ENCODE_LOOKUP;HT_TYAPP_SUBST;MAP] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_plain_vars = new_recursive_definition ht_plain_type_RECURSION
 `(ht_plain_vars HBoolT = []) /\
  (!x. ht_plain_vars (HVarT x) = [x]) /\
  (!a b. ht_plain_vars (HFunT a b) = APPEND (ht_plain_vars a) (ht_plain_vars b)) /\
  (!k xs. ht_plain_vars (HAppT k xs) = ht_plain_varlist xs) /\
  (ht_plain_varlist [] = []) /\
  (!x xs. ht_plain_varlist (CONS x xs) = APPEND (ht_plain_vars x) (ht_plain_varlist xs))`;;

let HT_ENCODE_VARIABLES = prove
 (`(!t. ht_tyvars (ht_encode_type t) = ht_plain_vars t) /\
   (!ts. ht_tyvars (ht_tyargs (ht_encode_types ts)) = ht_plain_varlist ts)`,
  MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_plain_vars;ht_encode_type;ht_tyapp;ht_tyargs;ht_tyvars;HT_STAMP_RIGID;APPEND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;
