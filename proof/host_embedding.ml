(* Transport from the universe of the checker semantics to host HOL types.
   Each encoder maps a host type bijectively onto a small domain.
   Arrow types use the full space, including at higher order. *)
needs "../proof/fermat_existence.ml";;

let ht_carrier = new_definition
 `ht_carrier (e:B->A) = IMAGE e (:B)`;;

let ht_emb = new_definition
 `ht_emb (u:ht_cosmos) (e:B->A) <=>
    ht_usmall u (ht_carrier e) /\ (!x y. e x = e y <=> x = y)`;;

let ht_invcode = new_definition
 `ht_invcode (e:B->A) y = @x. e x = y`;;

let ht_fmap = new_definition
 `ht_fmap (u:ht_cosmos) (e:B->A) (d:C->A) f =
    ht_ulam u (ht_carrier e) (\y. d (f (ht_invcode e y)))`;;

let HT_CARRIER = prove
 (`!(e:B->A) y. y IN ht_carrier e <=> ?x. e x = y`,
  REWRITE_TAC[ht_carrier;IN_IMAGE;IN_UNIV] THEN MESON_TAC[]);;

let HT_CARRIER_IN = prove
 (`!(e:B->A) x. e x IN ht_carrier e`,
  REWRITE_TAC[HT_CARRIER] THEN MESON_TAC[]);;

let HT_INV_CODE = prove
 (`!(e:B->A) y. y IN ht_carrier e ==> e (ht_invcode e y) = y`,
  REWRITE_TAC[ht_invcode;HT_CARRIER] THEN MESON_TAC[SELECT_AX]);;

let HT_EMB_RECOVER = prove
 (`!(u:ht_cosmos) (e:B->A) x.
     ht_emb u e ==> ht_invcode e (e x) = x`,
  REWRITE_TAC[ht_emb] THEN MESON_TAC[HT_INV_CODE;HT_CARRIER_IN]);;

let HT_EMB_SMALL = prove
 (`!(u:ht_cosmos) (e:B->A). ht_emb u e ==> ht_usmall u (ht_carrier e)`,
  SIMP_TAC[ht_emb]);;

let HT_EMB_BOOL = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==> ht_emb u (ht_bit u)`,
  SIMP_TAC[ht_emb;ht_carrier;GSYM ht_ubool;HT_UBOOL_SMALL;HT_BIT_EQ]);;

let HT_FMAP_APPLY = prove
 (`!(u:ht_cosmos) (e:B->A) (d:C->A) f x.
     ht_universe_ok u /\ ht_emb u e ==>
     ht_uapp u (ht_fmap u e d f) (e x) = d (f x)`,
  SIMP_TAC[ht_fmap;HT_UAPP;HT_EMB_SMALL;HT_CARRIER_IN;HT_EMB_RECOVER]);;

let HT_FMAP_LAMBDA = prove
 (`!(u:ht_cosmos) (e:B->A) (d:C->A) f g.
     ht_universe_ok u /\ ht_emb u e /\ (!x. f (e x) = d (g x))
     ==> ht_ulam u (ht_carrier e) f = ht_fmap u e d g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fmap] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_ULAM_EQ;HT_EMB_SMALL] THEN
  REWRITE_TAC[HT_CARRIER] THEN ASM_MESON_TAC[HT_EMB_RECOVER]);;

let HT_FMAP_SPACE = prove
 (`!(u:ht_cosmos) (e:B->A) (d:C->A).
    ht_universe_ok u /\ ht_emb u e ==>
    ht_uspace u (ht_carrier e) (ht_carrier d) = ht_carrier (ht_fmap u e d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXTENSION;HT_CARRIER] THEN
  X_GEN_TAC `p:A` THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `\x:B. ht_invcode (d:C->A) (ht_uapp (u:ht_cosmos) p (e x))` THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `ht_ulam (u:ht_cosmos) (ht_carrier (e:B->A)) (\x. ht_uapp u p x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC HT_ETA_CODE THEN EXISTS_TAC `ht_carrier (d:C->A)` THEN
      ASM_SIMP_TAC[HT_EMB_SMALL];
      MATCH_MP_TAC HT_FMAP_LAMBDA THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC HT_INV_CODE THEN
      MATCH_MP_TAC HT_UAPP_IN THEN EXISTS_TAC `ht_carrier (e:B->A)` THEN
      ASM_SIMP_TAC[HT_CARRIER_IN;HT_EMB_SMALL]];
    DISCH_THEN (CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[ht_fmap] THEN MATCH_MP_TAC HT_USPACE_IN THEN REWRITE_TAC[HT_CARRIER_IN]]);;

let HT_EMB_FMAP = prove
 (`!(u:ht_cosmos) (e:B->A) (d:C->A).
    ht_universe_ok u /\ ht_emb u e /\ ht_emb u d ==> ht_emb u (ht_fmap u e d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_emb] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM HT_FMAP_SPACE;HT_USPACE_SMALL;HT_EMB_SMALL];
    REPEAT GEN_TAC THEN EQ_TAC THENL [DISCH_TAC;SIMP_TAC[]] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    FIRST_X_ASSUM (MP_TAC o AP_TERM `\p:A. ht_uapp (u:ht_cosmos) p ((e:B->A) x)` o
      check (is_eq o concl)) THEN
    ASM_SIMP_TAC[HT_FMAP_APPLY] THEN ASM_MESON_TAC[ht_emb]]);;
