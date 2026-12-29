(* The translation of a proper instance works in both directions.
   A witness in the encoded calculus need be proper only where the
   original type uses it. Restrict its domain before decoding it. *)
needs "../proof/type_translation.ml";;
needs "../proof/type_context.ml";;

let ht_decode_type = new_definition
 `ht_decode_type t = @u. ht_encode_type u = t`;;

let HT_DECODE_ENCODE = prove
 (`!t. ht_decode_type (ht_encode_type t) = t`,
  REWRITE_TAC[ht_decode_type;HT_ENCODE_INJ;SELECT_REFL]);;

let HT_DECODE_OK = prove
 (`!sigty t. ht_type_ok sigty t ==>
    ht_plain_ok sigty (ht_decode_type t) /\ ht_encode_type (ht_decode_type t) = t`,
  MESON_TAC[HT_ENCODE_RANGE;HT_DECODE_ENCODE]);;

let ht_decode_on = new_definition
 `ht_decode_on sub xs = MAP (\x. ht_decode_type (TYPE_SUBST sub (Tyvar x)),x) xs`;;

let HT_DECODE_ON = prove
 (`!sub xs x. MEM x xs ==>
    ht_plain_subst (ht_decode_on sub xs) (HVarT x) = ht_decode_type (TYPE_SUBST sub (Tyvar x))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_plain_subst;ht_decode_on;MEM;MAP;REV_ASSOCD] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_plain_subst;ht_decode_on]) THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_ENCODE_VAR_SUBST = prove
 (`!sub x. TYPE_SUBST (ht_encode_sub sub) (Tyvar x) =
    ht_encode_type (ht_plain_subst sub (HVarT x))`,
  REWRITE_TAC[HT_ENCODE_SUBSTITUTION;ht_encode_type]);;

let HT_DECODE_SUBSTITUTION = prove
 (`!sigty sub xs t.
    (!x. MEM x xs ==> ht_type_ok sigty (TYPE_SUBST sub (Tyvar x))) /\
    (!x. MEM x (ht_plain_vars t) ==> MEM x xs)
    ==> ht_encode_type (ht_plain_subst (ht_decode_on sub xs) t) = TYPE_SUBST sub (ht_encode_type t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[HT_ENCODE_SUBSTITUTION] THEN
  ONCE_REWRITE_TAC[HT_TYVARS_SUBST] THEN REWRITE_TAC[HT_ENCODE_VARIABLES] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[HT_ENCODE_VAR_SUBST] THEN
  ASM_SIMP_TAC[HT_DECODE_ON] THEN ASM_MESON_TAC[HT_DECODE_OK]);;

let ht_plain_instance = new_definition
 `ht_plain_instance sigty a b <=>
    ?sub. ht_plain_subst sub a = b /\
      (!x. MEM x (ht_plain_vars a) ==> ht_plain_ok sigty (ht_plain_subst sub (HVarT x)))`;;

let HT_PLAIN_PROPER = prove
 (`!sigty a b. ht_proper_instance sigty (ht_encode_type a) (ht_encode_type b) <=>
               ht_plain_instance sigty a b`,
  REWRITE_TAC[ht_proper_instance;ht_plain_instance;HT_ENCODE_VARIABLES] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `ht_decode_on sub (ht_plain_vars a)` THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM HT_ENCODE_INJ] THEN
      MP_TAC(SPECL [`sigty:num->num->bool`;`sub:(type#type)list`;`ht_plain_vars a`;
        `a:ht_plain_type`] HT_DECODE_SUBSTITUTION) THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[HT_DECODE_ON] THEN ASM_MESON_TAC[HT_DECODE_OK]];
    EXISTS_TAC `ht_encode_sub sub` THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM (CONJUNCT1(SPEC_ALL HT_ENCODE_SUBSTITUTION))] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[HT_ENCODE_VAR_SUBST;HT_ENCODE_OK]]]);;

let HT_PLAIN_INSTANCE = prove
 (`!sigty a b. ht_plain_ok sigty a /\ ht_plain_ok sigty b ==>
    (ht_instance_of (ht_encode_type a) (ht_encode_type b) <=> ht_plain_instance sigty a b)`,
  MESON_TAC[HT_INSTANCE_OF;HT_ENCODE_FORMATION;HT_PLAIN_PROPER]);;
