(* The equality test need not recognize every equality. Whenever it
   does split the node, its two sides are live and have equal types. *)
needs "../../proof/bin_decompose_rows.ml";;

let ht_dc_form = new_definition
 `ht_dc_form live g i l r <=>
    live i /\ ht_bt_sentence g l r = ht_plain_view (g i) /\
    (if r = word 0 then l = i else ht_bt_legal live g l r /\ ht_bt_type (g i) = HBoolT)`;;

let HT_DC_LEGAL = prove
 (`!live g i l r. ht_dc_form live g i l r /\ ht_bt_type (g i) = HBoolT
    ==> ht_bt_legal live g l r`,
  REWRITE_TAC[ht_dc_form;ht_bt_legal] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `r:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_DN_APP_TYPE = prove
 (`!f x b. ht_plain_has_type (HAppM f x) b
    ==> ?a. ht_plain_has_type f (HFunT a b) /\ ht_plain_has_type x a`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ht_plain_has_type_CASES] THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"] THEN MESON_TAC[]);;

let HT_DC_TYPE = prove
 (`!t u a b. ht_plain_has_type (HAppM (HAppM (HEqM a) t) u) b
    ==> ht_bt_type t = a /\ ht_bt_type u = a /\ b = HBoolT`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `c:ht_plain_type`
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) o MATCH_MP HT_DN_APP_TYPE) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:ht_plain_type` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)
     o MATCH_MP HT_DN_APP_TYPE) THEN
  GEN_REWRITE_TAC LAND_CONV [ht_plain_has_type_CASES] THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm";injectivity "ht_plain_type"]
  THEN ASM_MESON_TAC[HT_BT_TYPE]);;

let HT_DC_EQUATION = prove
 (`!es live g i l r a b.
    live i /\ live l /\ live r /\ ~(r = word 0) /\ ht_pgood es (g i) b /\
    g i = HAppM (HAppM (HEqM a) (g l)) (g r)
    ==> ht_dc_form live g i l r`,
  REWRITE_TAC[ht_pgood;ht_plain_good;ht_dc_form;ht_bt_sentence;ht_bt_legal] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_plain_view;ht_plain_eq] THEN
  ASM_MESON_TAC[HT_DC_TYPE;HT_BT_TYPE]);;

let ht_dn_theory =
   [`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;`table:int32->ht_plain_type`;
    `limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;
    `n:num`;`p:num`;`g:int32->ht_plain_tm`;`nodes:int64`;`nt:int64`;`s:x86state`];;

let ht_dn_open th i =
  MP_TAC(SPECL (ht_dn_theory @ [i]) th) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC];;

let HT_DC_SIDES = prove
 (`!es bits table limit leaf n p g nodes nt s i.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_leaves leaf /\ ht_dc_eqleaf leaf /\ ht_bin_live 1 n p i /\
    ht_dc_test (ht_dn_head nodes s i)
       (ht_dn_head nodes s (ht_dn_left nodes s i))
       (ht_dn_head nodes s (ht_dn_left nodes s (ht_dn_left nodes s i)))
    ==> ht_dc_form (ht_bin_live 1 n p) g i
         (ht_dn_right nodes s (ht_dn_left nodes s i)) (ht_dn_right nodes s i)`,
  REWRITE_TAC[ht_dc_test] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_BT_ROW THEN
  ht_dn_open HT_DN_APP `i:int32` THEN ht_dn_open HT_DN_APP `ht_dn_left nodes s i` THEN
  ht_dn_open HT_DN_EQ `ht_dn_left nodes s (ht_dn_left nodes s i)` THEN
  MATCH_MP_TAC HT_DC_EQUATION THEN
  MAP_EVERY EXISTS_TAC [`es:ht_plain_entry list`;`a:ht_plain_type`;`ht_bt_type ((g:int32->ht_plain_tm) i)`] THEN
  REPEAT(FIRST[FIRST_ASSUM ACCEPT_TAC;CONJ_TAC]) THENL
   [UNDISCH_TAC `ht_bin_live 1 n p (ht_dn_right nodes s i)` THEN
    REWRITE_TAC[ht_bin_live;GSYM VAL_EQ_0] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;
