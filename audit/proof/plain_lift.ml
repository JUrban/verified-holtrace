(* The intermediate sequent produced by an inference can use any
   binder names. Lift its alpha classes first and use the language
   invariant again on the matched, published representative. *)
needs "../proof/plain_rules.ml";;
needs "../proof/type_rules.ml";;

let ht_to_view = new_definition
 `ht_to_view p = ht_plain_view (ht_decode_tm p)`;;

let ht_direct_lift = new_definition
 `ht_direct_lift ds facts h p <=>
    ?hs t. ht_image h = IMAGE ht_view_code hs /\ ht_localize p [] = ht_view_code t /\
       ht_plain_derives (ht_arity ds) (ht_plain_symbol ds) facts hs t`;;

let ht_lift_db = new_definition
 `ht_lift_db ds facts db <=>
    !i h p. ht_get db i h p ==>
      ht_in_language ds p /\ ht_wt p /\ typeof p = Bool /\
      ?hs. ht_image h = IMAGE ht_view_code hs /\
          ht_plain_derives (ht_arity ds) (ht_plain_symbol ds) facts hs (ht_to_view p)`;;

let HT_LIFT_MATCH = prove
 (`!ds facts h p k q. ht_direct_lift ds facts h p /\ ht_matches (h,p) (k,q)
    ==> ht_direct_lift ds facts k q`,
  REWRITE_TAC[ht_direct_lift;HT_EMIT_CLAIM;ht_emit_claim] THEN MESON_TAC[]);;

let HT_TO_VIEW = prove
 (`!ds t. ht_in_language ds t ==> ht_localize t [] = ht_view_code (ht_to_view t)`,
  REWRITE_TAC[ht_to_view;HT_PLAIN_VIEW] THEN MESON_TAC[HT_ENCODE_TM]);;

let HT_TO_VIEW_ALPHA = prove
 (`!ds t u. ht_in_language ds t /\ ht_in_language ds u /\ ACONV t u ==>
    ht_to_view t = ht_to_view u`,
  MESON_TAC[HT_TO_VIEW;HT_LOCAL_ACONV;HT_VIEW_CODE_INJ]);;

let HT_LIFT_DB = prove
 (`!policy ds facts db.
    (!i h p. ht_get db i h p ==> ht_xproof policy ds h p /\ ht_direct_lift ds facts h p) ==>
    ht_lift_db ds facts db`,
  REWRITE_TAC[ht_lift_db] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN (fun h -> FIRST_ASSUM (MP_TAC o C MATCH_MP h)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ALL;GSYM HT_HAS_TYPE] o MATCH_MP HT_XPROOF_FORMED)
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_direct_lift])) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `hs:ht_view_tm->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ht_to_view p = t` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM HT_VIEW_CODE_INJ] THEN
    MP_TAC(SPECL [`ds:ht_entry list`;`p:term`] HT_TO_VIEW) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

let HT_TO_VIEW_EQ = prove
 (`!l r. ht_to_view (l === r) =
          ht_plain_eq (ht_decode_type (typeof l)) (ht_to_view l) (ht_to_view r)`,
  REWRITE_TAC[ht_to_view;equation;ht_decode_tm;ht_plain_view;ht_plain_eq]);;

let HT_LIFT_EQ = prove
 (`!ds facts db i h l r. ht_lift_db ds facts db /\ ht_get db i h (l === r) ==>
    ht_in_language ds l /\ ht_in_language ds r /\ ht_wt l /\ ht_wt r /\ typeof l = typeof r /\
    (?hs. ht_image h = IMAGE ht_view_code hs /\
      ht_plain_derives (ht_arity ds) (ht_plain_symbol ds) facts hs
        (ht_plain_eq (ht_decode_type (typeof l)) (ht_to_view l) (ht_to_view r)))`,
  REWRITE_TAC[ht_lift_db] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (fun h -> MP_TAC (MATCH_MP (CONJUNCT1 h) (CONJUNCT2 h))) THEN
  REWRITE_TAC[HT_TO_VIEW_EQ] THEN REWRITE_TAC[equation;ht_wt;ht_in_language;typeof;codomain;type_INJ] THEN
  MESON_TAC[]);;

let HT_LIFT_TERM = prove
 (`!ds t. ht_signature ds /\ ht_in_language ds t /\ ht_wt t ==>
    ht_plain_good (ht_arity ds) (ht_plain_symbol ds) (ht_decode_tm t) (ht_decode_type (typeof t))`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP HT_PLAIN_JUDGMENT) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM;ht_plain_good] THEN MESON_TAC[HT_DECODE_TM]);;

let HT_PLAIN_ARROW = prove
 (`!sigty a b. ht_type_ok sigty a /\ ht_type_ok sigty b ==>
    ht_decode_type (Fun a b) = HFunT (ht_decode_type a) (ht_decode_type b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN (STRIP_ASSUME_TAC o MATCH_MP HT_DECODE_OK)) THEN
  MP_TAC(SPEC `HFunT (ht_decode_type a) (ht_decode_type b)` HT_DECODE_ENCODE) THEN
  ASM_REWRITE_TAC[ht_encode_type]);;

let HT_PLAIN_BOOL = prove
 (`ht_decode_type Bool = HBoolT`,
  MP_TAC(SPEC `HBoolT` HT_DECODE_ENCODE) THEN REWRITE_TAC[ht_encode_type]);;

let HT_VIEW_CODE_EQ = prove
 (`!a l r. ht_view_code (ht_plain_eq a l r) =
           ht_image_eq (ht_encode_type a) (ht_view_code l) (ht_view_code r)`,
  REWRITE_TAC[ht_plain_eq;ht_view_code;ht_image_eq]);;

let HT_VIEW_CODE_ABS = prove
 (`!x a l. ht_view_code (ht_plain_abs x a l) =
    HLam (ht_encode_type a) (ht_close (Var x (ht_encode_type a)) 0 (ht_view_code l))`,
  REWRITE_TAC[ht_plain_abs;ht_view_code;HT_VIEW_CODE_CLOSE]);;

let HT_LIFT_ORIGIN = prove
 (`!ds t. ht_in_language ds t /\ ht_wt t ==>
    ht_localize t [] = ht_view_code (ht_to_view t) /\
    ht_type_ok (ht_arity ds) (typeof t) /\
    ht_encode_type (ht_decode_type (typeof t)) = typeof t`,
  MESON_TAC[HT_TO_VIEW;HT_LANGUAGE_TYPE;HT_DECODE_OK]);;

let HT_LIFT_REFL = prove
 (`!ds facts t. ht_signature ds /\ ht_in_language ds t /\ ht_wt t ==>
    ht_direct_lift ds facts [] (t === t)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC (MATCH_MP HT_LIFT_ORIGIN (CONJUNCT2 th)) THEN
    ASSUME_TAC (MATCH_MP HT_LIFT_TERM th)) THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`{}:ht_view_tm->bool`;`ht_plain_eq (ht_decode_type (typeof t)) (ht_to_view t) (ht_to_view t)`] THEN
  ASM_REWRITE_TAC[HT_IMAGE_BASE;IMAGE_CLAUSES;HT_IMAGE_EQ;HT_VIEW_CODE_EQ] THEN
  REWRITE_TAC[ht_to_view] THEN MATCH_MP_TAC (ht_plain_rule 1) THEN ASM_REWRITE_TAC[]);;

let HT_LIFT_ASSUME = prove
 (`!ds facts t. ht_signature ds /\ ht_in_language ds t /\ ht_wt t /\ typeof t = Bool ==>
    ht_direct_lift ds facts [t] t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC [`{ht_to_view t}`;`ht_to_view t`] THEN
  ASM_SIMP_TAC[HT_IMAGE_BASE;IMAGE_CLAUSES;SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  REWRITE_TAC[ht_to_view] THEN MATCH_MP_TAC (ht_plain_rule 2) THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`t:term`] HT_LIFT_TERM) THEN ASM_REWRITE_TAC[HT_PLAIN_BOOL]);;

let HT_LIFT_BETA = prove
 (`!ds facts x a t. ht_signature ds /\ ht_type_ok (ht_arity ds) a /\
    ht_in_language ds t /\ ht_wt t ==> ht_direct_lift ds facts []
     (Comb (Abs (ht_user x) a t) (Var (ht_user x) a) === t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`t:term`] HT_LIFT_ORIGIN) THEN
  MP_TAC (SPECL [`ht_arity ds`;`a:type`] HT_DECODE_OK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`{}:ht_view_tm->bool`;`ht_plain_eq (ht_decode_type (typeof t))
       (HVApp (ht_plain_abs (ht_user x) (ht_decode_type a) (ht_to_view t))
              (HVFree (ht_user x) (ht_decode_type a))) (ht_to_view t)`] THEN
  ASM_REWRITE_TAC[HT_IMAGE_BASE;IMAGE_CLAUSES;HT_IMAGE_EQ;HT_VIEW_CODE_EQ;HT_VIEW_CODE_ABS;
    ht_view_code;typeof;codomain;HT_LOCAL_BIND;ht_localize;ht_find_ref] THEN
  REWRITE_TAC[ht_to_view] THEN MATCH_MP_TAC (ht_plain_rule 3) THEN
  ASM_SIMP_TAC[HT_LIFT_TERM]);;
