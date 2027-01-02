(* The builder can allocate a parent before the capture guard has
   run. Consequently typing and the filter bound must hold even for
   books which have no capture-safe completion. *)
needs "../../proof/bin_capture.ml";;

let ht_bb_result = new_definition
 `ht_bb_result es bits mask g b p t <=>
    ht_mb_match bits mask g b p t /\ (!a. ht_pgood es p a ==> ht_pgood es t a)`;;

let HT_BB_TYPE = prove
 (`!es p a b. ht_pgood es p a /\ ht_pgood es p b ==> a = b`,
  REWRITE_TAC[ht_pgood;ht_plain_good] THEN
  MESON_TAC[HT_ENCODE_HAS_TYPE;WELLTYPED_LEMMA;HT_ENCODE_INJ]);;

let HT_BB_REF = prove
 (`!es bits mask g b p t a.
    ht_mb_match bits mask g b p t /\ ht_pgood es p a /\ ht_pgood es t a
    ==> ht_bb_result es bits mask g b p t`,
  REWRITE_TAC[ht_bb_result] THEN MESON_TAC[HT_BB_TYPE]);;

let HT_BB_SKIP = prove
 (`!es bits mask g b p f.
    ht_bin_filter bits p f /\ word_and f mask = word 0
    ==> ht_bb_result es bits mask g b p p`,
  REWRITE_TAC[ht_bb_result] THEN MESON_TAC[HT_MB_SKIP]);;

let HT_BB_VALUE = prove
 (`!es bits mask live g b i.
    ht_mb_valid es bits mask live g b /\ ~(ht_mb_map b i = word 0)
    ==> ht_bb_result es bits mask g b (g i) (g (ht_mb_map b i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_bb_result] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_MB_VALUE THEN MAP_EVERY EXISTS_TAC
      [`es:ht_plain_entry list`;`live:int32->bool`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_mt_reg `ht_mb_valid` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mb_valid]) THEN
  SUBGOAL_THEN `MEM (i:int32) (ht_mb_bound b)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `MEM (i:int32) (ht_mb_bound b)`))) THEN
  ASM_REWRITE_TAC[ht_pgood;ht_plain_good] THEN X_GEN_TAC `c:ht_plain_type` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ht_plain_has_type_CASES] THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"] THEN
  ASM_MESON_TAC[ht_pgood;ht_plain_good]);;

let HT_BB_APP_GOOD = prove
 (`!es p q t u a.
    (!k. ht_pgood es p k ==> ht_pgood es t k) /\
    (!k. ht_pgood es q k ==> ht_pgood es u k) /\ ht_pgood es (HAppM p q) a
    ==> ht_pgood es (HAppM t u) a`,
  REWRITE_TAC[ht_pgood;ht_plain_good;ht_plain_language] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_plain_has_type (HAppM p q) a` THEN
  GEN_REWRITE_TAC LAND_CONV [ht_plain_has_type_CASES] THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"] THEN
  ASM_MESON_TAC[ht_plain_has_type_RULES]);;

let HT_BB_ABS_GOOD = prove
 (`!es n a p t k.
    (!d. ht_pgood es p d ==> ht_pgood es t d) /\ ht_pgood es (HAbsM n a p) k
    ==> ht_pgood es (HAbsM n a t) k`,
  REWRITE_TAC[ht_pgood;ht_plain_good;ht_plain_language] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_plain_has_type (HAbsM n a p) k` THEN
  GEN_REWRITE_TAC LAND_CONV [ht_plain_has_type_CASES] THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"] THEN
  ASM_MESON_TAC[ht_plain_has_type_RULES]);;

let HT_BB_APP = prove
 (`!es bits mask g b p q t u.
    ht_bb_result es bits mask g b p t /\ ht_bb_result es bits mask g b q u
    ==> ht_bb_result es bits mask g b (HAppM p q) (HAppM t u)`,
  REWRITE_TAC[ht_bb_result] THEN MESON_TAC[HT_MB_COMB;HT_BB_APP_GOOD]);;

let HT_BB_ABS = prove
 (`!es bits mask g b i x a p t.
    MEM i (ht_mb_passed b) /\ g i = HVarM (ht_user x) a /\ ht_bb_result es bits mask g b p t
    ==> ht_bb_result es bits mask g b (HAbsM (ht_user x) a p) (HAbsM (ht_user x) a t)`,
  REWRITE_TAC[ht_bb_result] THEN MESON_TAC[HT_MB_ABS;HT_BB_ABS_GOOD]);;
