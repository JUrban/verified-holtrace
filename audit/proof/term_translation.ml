(* The direct term syntax uses Model's binder names. The signature
   check distinguishes user variables from opaque declared constants.
   Fresh local binders produced during an inference may use any name. *)
needs "../proof/type_instance.ml";;

let ht_plain_tm_INDUCT,ht_plain_tm_RECURSION = define_type
 "ht_plain_tm = HVarM string ht_plain_type | HEqM ht_plain_type | HSelM ht_plain_type
              | HAppM ht_plain_tm ht_plain_tm | HAbsM string ht_plain_type ht_plain_tm";;

let ht_encode_tm = new_recursive_definition ht_plain_tm_RECURSION
 `(!s ty. ht_encode_tm (HVarM s ty) = Var s (ht_encode_type ty)) /\
  (!ty. ht_encode_tm (HEqM ty) = Equal (ht_encode_type ty)) /\
  (!ty. ht_encode_tm (HSelM ty) = Select (ht_encode_type ty)) /\
  (!f x. ht_encode_tm (HAppM f x) = Comb (ht_encode_tm f) (ht_encode_tm x)) /\
  (!s ty t. ht_encode_tm (HAbsM s ty t) = Abs s (ht_encode_type ty) (ht_encode_tm t))`;;

let ht_decode_tm = new_recursive_definition term_RECURSION
 `(!s ty. ht_decode_tm (Var s ty) = HVarM s (ht_decode_type ty)) /\
  (!ty. ht_decode_tm (Equal ty) = HEqM (ht_decode_type ty)) /\
  (!ty. ht_decode_tm (Select ty) = HSelM (ht_decode_type ty)) /\
  (!f x. ht_decode_tm (Comb f x) = HAppM (ht_decode_tm f) (ht_decode_tm x)) /\
  (!s ty t. ht_decode_tm (Abs s ty t) = HAbsM s (ht_decode_type ty) (ht_decode_tm t))`;;

let HT_DECODE_TM = prove
 (`!t. ht_decode_tm (ht_encode_tm t) = t`,
  MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_decode_tm;ht_encode_tm;HT_DECODE_ENCODE] THEN MESON_TAC[]);;

let HT_ENCODE_TM_INJ = prove
 (`!t u. ht_encode_tm t = ht_encode_tm u <=> t = u`,
  MESON_TAC[HT_DECODE_TM]);;

let HT_ENCODE_TM = prove
 (`!ds t. ht_in_language ds t ==> ht_encode_tm (ht_decode_tm t) = t`,
  GEN_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_language;ht_decode_tm;ht_encode_tm;term_INJ] THEN MESON_TAC[HT_DECODE_OK]);;

let ht_plain_has_type_RULES,ht_plain_has_type_INDUCT,ht_plain_has_type_CASES =
 new_inductive_definition
 `(!x ty. ht_plain_has_type (HVarM x ty) ty) /\
  (!ty. ht_plain_has_type (HEqM ty) (HFunT ty (HFunT ty HBoolT))) /\
  (!ty. ht_plain_has_type (HSelM ty) (HFunT (HFunT ty HBoolT) ty)) /\
  (!f x a b. ht_plain_has_type f (HFunT a b) /\ ht_plain_has_type x a
              ==> ht_plain_has_type (HAppM f x) b) /\
  (!x a t b. ht_plain_has_type t b ==> ht_plain_has_type (HAbsM x a t) (HFunT a b))`;;

let HT_ENCODE_HAS_TYPE = prove
 (`!t ty. ht_plain_has_type t ty ==> ht_encode_tm t has_type (ht_encode_type ty)`,
  MATCH_MP_TAC ht_plain_has_type_INDUCT THEN REWRITE_TAC[ht_encode_tm;ht_encode_type] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[has_type_RULES]);;

let HT_ENCODE_ARROW = prove
 (`!a b c. ht_encode_type a = Fun (ht_encode_type b) c ==>
    ?d. a = HFunT b d /\ ht_encode_type d = c`,
  GEN_TAC THEN STRUCT_CASES_TAC (SPEC `a:ht_plain_type` (CONJUNCT1 (cases "ht_plain_type"))) THEN
  REWRITE_TAC[ht_encode_type;type_DISTINCT;HT_ENCODE_SEPARATE;type_INJ;HT_ENCODE_INJ;
              injectivity "ht_plain_type"] THEN MESON_TAC[]);;

let HT_REFLECT_HAS_TYPE = prove
 (`!t ty. ht_encode_tm t has_type ty ==> ?a. ht_plain_has_type t a /\ ht_encode_type a = ty`,
  MATCH_MP_TAC ht_plain_tm_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (DISCH_TAC THEN GEN_TAC) THEN GEN_REWRITE_TAC LAND_CONV [has_type_CASES] THEN
  REWRITE_TAC[ht_encode_tm;term_INJ;term_DISTINCT] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `a1:ht_plain_type` THEN ASM_REWRITE_TAC[ht_plain_has_type_RULES];
    EXISTS_TAC `HFunT a (HFunT a HBoolT)` THEN ASM_REWRITE_TAC[ht_plain_has_type_RULES;ht_encode_type];
    EXISTS_TAC `HFunT (HFunT a HBoolT) a` THEN ASM_REWRITE_TAC[ht_plain_has_type_RULES;ht_encode_type];
    ASM_MESON_TAC[HT_ENCODE_ARROW;ht_plain_has_type_RULES];
    ASM_MESON_TAC[ht_plain_has_type_RULES;ht_encode_type]]);;

let HT_ENCODE_TYPING = prove
 (`!t ty. ht_encode_tm t has_type (ht_encode_type ty) <=> ht_plain_has_type t ty`,
  MESON_TAC[HT_REFLECT_HAS_TYPE;HT_ENCODE_INJ;HT_ENCODE_HAS_TYPE]);;
