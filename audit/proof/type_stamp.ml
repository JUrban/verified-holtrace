(* Representation for the extended syntax, not the interpretation of a
   type definition in Model. Only proper types can be used in sequents.
   In particular the raw Ind leaf belongs to the constructor codes. *)
needs "../proof/context.ml";;

let ht_stamp = new_recursive_definition num_RECURSION
 `(ht_stamp 0 = Bool) /\ (ht_stamp (SUC k) = Fun Bool (ht_stamp k))`;;

let ht_tyargs = new_recursive_definition list_RECURSION
 `(ht_tyargs [] = Bool) /\
  (ht_tyargs (CONS x xs) = Fun x (ht_tyargs xs))`;;

let ht_tyapp = new_definition
 `ht_tyapp k xs = Fun Ind (Fun (ht_stamp k) (ht_tyargs xs))`;;

let HT_STAMP_INJ = prove
 (`!k j. ht_stamp k = ht_stamp j <=> k = j`,
  INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_stamp;type_DISTINCT;type_INJ;NOT_SUC;SUC_INJ]);;

let HT_TYARGS_INJ = prove
 (`!xs ys. ht_tyargs xs = ht_tyargs ys <=> xs = ys`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_tyargs;type_INJ;type_DISTINCT;CONS_11;NOT_CONS_NIL]);;

let HT_TYAPP_INJ = prove
 (`!k j xs ys. ht_tyapp k xs = ht_tyapp j ys <=> k = j /\ xs = ys`,
  REWRITE_TAC[ht_tyapp;type_INJ;HT_TYARGS_INJ;HT_STAMP_INJ]);;

let HT_STAMP_RIGID = prove
 (`!sub k. TYPE_SUBST sub (ht_stamp k) = ht_stamp k /\ ht_tyvars (ht_stamp k) = []`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ht_stamp;TYPE_SUBST;ht_tyvars;APPEND]);;

let HT_TYARGS_SUBST = prove
 (`!sub xs. TYPE_SUBST sub (ht_tyargs xs) = ht_tyargs (MAP (TYPE_SUBST sub) xs)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_tyargs;TYPE_SUBST;MAP]);;

let HT_TYAPP_SUBST = prove
 (`!sub k xs. TYPE_SUBST sub (ht_tyapp k xs) = ht_tyapp k (MAP (TYPE_SUBST sub) xs)`,
  REWRITE_TAC[ht_tyapp;TYPE_SUBST;HT_STAMP_RIGID;HT_TYARGS_SUBST]);;

let HT_TYARGS_VARS = prove
 (`!x xs. MEM x (ht_tyvars (ht_tyargs xs)) <=> ?t. MEM t xs /\ MEM x (ht_tyvars t)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_tyargs;ht_tyvars;MEM;MEM_APPEND] THEN
  ASM_MESON_TAC[]);;

let HT_TYAPP_VARS = prove
 (`!x k xs. MEM x (ht_tyvars (ht_tyapp k xs)) <=> ?t. MEM t xs /\ MEM x (ht_tyvars t)`,
  REWRITE_TAC[ht_tyapp;ht_tyvars;HT_STAMP_RIGID;APPEND;HT_TYARGS_VARS]);;

(* sigty k n means that index k has arity n. The initial signature
   reserves index zero, arity zero for HOL's individual type. *)
let ht_type_ok_RULES,ht_type_ok_INDUCT,ht_type_ok_CASES = new_inductive_definition
 `ht_type_ok sigty Bool /\
  (!x. ht_type_ok sigty (Tyvar x)) /\
  (!a b. ht_type_ok sigty a /\ ht_type_ok sigty b ==> ht_type_ok sigty (Fun a b)) /\
  (!k xs. sigty k (LENGTH xs) /\ (!t. MEM t xs ==> ht_type_ok sigty t)
          ==> ht_type_ok sigty (ht_tyapp k xs))`;;

let HT_NO_IND = prove
 (`!sigty. ~ht_type_ok sigty Ind`,
  ONCE_REWRITE_TAC[ht_type_ok_CASES] THEN REWRITE_TAC[ht_tyapp;type_DISTINCT]);;

let HT_TYAPP_NOT_FUN = prove
 (`!sigty a b k xs. ht_type_ok sigty a ==> ~(ht_tyapp k xs = Fun a b)`,
  REWRITE_TAC[ht_tyapp;type_INJ] THEN MESON_TAC[HT_NO_IND]);;

let HT_TYPE_OK_APP = prove
 (`!sigty k xs. ht_type_ok sigty (ht_tyapp k xs) <=>
     sigty k (LENGTH xs) /\ (!t. MEM t xs ==> ht_type_ok sigty t)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[ht_type_ok_CASES]) THEN
    REWRITE_TAC[HT_TYAPP_INJ] THEN
    SUBGOAL_THEN
     `~(ht_tyapp k xs = Bool) /\ (!x. ~(ht_tyapp k xs = Tyvar x))`
     (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[ht_tyapp;type_DISTINCT];ALL_TAC] THEN
    MESON_TAC[HT_TYAPP_NOT_FUN];
    MESON_TAC[ht_type_ok_RULES]]);;

let HT_TYPE_OK_FUN = prove
 (`!sigty a b. ht_type_ok sigty a ==>
    (ht_type_ok sigty (Fun a b) <=> ht_type_ok sigty b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[ht_type_ok_CASES]) THEN
    REWRITE_TAC[type_DISTINCT;type_INJ] THEN ASM_MESON_TAC[HT_TYAPP_NOT_FUN];
    ASM_MESON_TAC[ht_type_ok_RULES]]);;

let HT_TYPE_OK_MONO = prove
 (`!sigty more. (!k n. sigty k n ==> more k n) ==>
    !t. ht_type_ok sigty t ==> ht_type_ok more t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_type_ok_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[HT_TYPE_OK_APP] THEN ASM_SIMP_TAC[ht_type_ok_RULES]);;

let HT_TYPE_OK_PARTS = prove
 (`!sigty a b. ht_type_ok sigty (Fun a b) /\ ~(a = Ind)
      ==> ht_type_ok sigty a /\ ht_type_ok sigty b`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o ONCE_REWRITE_RULE[ht_type_ok_CASES]) ASSUME_TAC) THEN
  REWRITE_TAC[ht_tyapp;type_INJ;type_DISTINCT] THEN ASM_MESON_TAC[]);;

let HT_TYPE_OK_SUBST = prove
 (`!sigty t. ht_type_ok sigty t ==> !sub.
     (!x. MEM x (ht_tyvars t) ==> ht_type_ok sigty (TYPE_SUBST sub (Tyvar x)))
     ==> ht_type_ok sigty (TYPE_SUBST sub t)`,
  GEN_TAC THEN MATCH_MP_TAC ht_type_ok_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TYPE_SUBST;ht_type_ok_RULES];
    REWRITE_TAC[ht_tyvars;MEM] THEN MESON_TAC[];
    REWRITE_TAC[ht_tyvars;MEM_APPEND;TYPE_SUBST] THEN
    MESON_TAC[el 2 (CONJUNCTS (SPEC `sigty:num->num->bool` ht_type_ok_RULES))];
    REWRITE_TAC[HT_TYAPP_VARS;HT_TYAPP_SUBST;HT_TYPE_OK_APP;LENGTH_MAP;MEM_MAP] THEN
    MESON_TAC[]]);;

let HT_TYPE_OK_SUBST_IND = prove
 (`!sigty t. ht_type_ok sigty t ==> !sub.
     (!x. MEM x (ht_tyvars t) ==> ~(TYPE_SUBST sub (Tyvar x) = Ind))
     ==> ~(TYPE_SUBST sub t = Ind)`,
  GEN_TAC THEN MATCH_MP_TAC ht_type_ok_INDUCT THEN
  REWRITE_TAC[ht_tyapp;TYPE_SUBST;type_DISTINCT;ht_tyvars;MEM] THEN MESON_TAC[]);;

let ht_type_ok_STRONG = derive_strong_induction(ht_type_ok_RULES,ht_type_ok_INDUCT);;

(* Only the raw sentinel needs to be excluded by the matcher. If all
   its bindings pass this check then a match between proper types
   induces a substitution by proper types on all scheme variables. *)
let HT_TYPE_OK_BINDINGS = prove
 (`!sigty t. ht_type_ok sigty t ==> !sub.
     ht_type_ok sigty (TYPE_SUBST sub t) /\
     (!x. MEM x (ht_tyvars t) ==> ~(TYPE_SUBST sub (Tyvar x) = Ind))
     ==> !x. MEM x (ht_tyvars t) ==> ht_type_ok sigty (TYPE_SUBST sub (Tyvar x))`,
  GEN_TAC THEN MATCH_MP_TAC ht_type_ok_STRONG THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_tyvars;MEM];
    REWRITE_TAC[ht_tyvars;MEM] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    REWRITE_TAC[ht_tyvars;MEM_APPEND;last (CONJUNCTS TYPE_SUBST)] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(TYPE_SUBST sub a = Ind)` ASSUME_TAC THENL
     [MP_TAC (SPECL [`sigty:num->num->bool`;`a:type`] HT_TYPE_OK_SUBST_IND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o SPEC `sub:(type#type)list`) THEN
      ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_MESON_TAC[HT_TYPE_OK_PARTS];
    REWRITE_TAC[HT_TYAPP_VARS;HT_TYAPP_SUBST;HT_TYPE_OK_APP;MEM_MAP] THEN
    MESON_TAC[]]);;

let ht_proper_instance = new_definition
 `ht_proper_instance sigty pat ty <=>
    ?sub. TYPE_SUBST sub pat = ty /\
      (!x. MEM x (ht_tyvars pat) ==> ht_type_ok sigty (TYPE_SUBST sub (Tyvar x)))`;;

let HT_TYPE_OK_SCHEME = prove
 (`!sigty pat ty. ht_type_ok sigty pat /\ ht_type_ok sigty ty ==>
    (ht_proper_instance sigty pat ty <=>
     TYPE_SUBST (ht_bindings pat ty) pat = ty /\
     (!v. ~MEM (Ind,v) (ht_bindings pat ty)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_proper_instance] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `sub:(type#type)list`
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
    REWRITE_TAC[HT_BINDINGS_COMPLETE;HT_BINDINGS] THEN ASM_MESON_TAC[HT_NO_IND];
    STRIP_TAC THEN EXISTS_TAC `ht_bindings pat ty` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`sigty:num->num->bool`;`pat:type`] HT_TYPE_OK_BINDINGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o SPEC `ht_bindings pat ty`) THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:string` THEN
    MP_TAC(SPECL [`pat:type`;`ht_bindings pat ty`;`Tyvar x`;`Ind`] HT_BINDINGS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* A witness that ordinary scheme matching alone would be unsound.
   The encoded individual type would be admitted as an instance of
   X -> bool -> bool by binding X to the reserved leaf. *)
let HT_TYPE_SENTINEL_TEST = prove
 (`!sigty. sigty 0 0 ==>
    ht_type_ok sigty (ht_tyapp 0 []) /\
    TYPE_SUBST [(Ind,Tyvar "X")] (Fun (Tyvar "X") (Fun Bool Bool)) = ht_tyapp 0 [] /\
    ~ht_proper_instance sigty (Fun (Tyvar "X") (Fun Bool Bool)) (ht_tyapp 0 [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[HT_TYPE_OK_APP;LENGTH;MEM] THEN
  REWRITE_TAC[ht_tyapp;ht_stamp;ht_tyargs;ht_proper_instance;TYPE_SUBST;
              REV_ASSOCD;type_INJ;ht_tyvars;APPEND;MEM] THEN MESON_TAC[HT_NO_IND]);;
