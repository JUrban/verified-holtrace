(* The two premises may use different representatives for their
   middle term. Alpha comparison identifies them in the direct view. *)
needs "../proof/plain_lift.ml";;

let HT_LIFT_MIDDLE = prove
 (`!ds t u. ht_in_language ds t /\ ht_in_language ds u /\ ht_wt t /\ ht_wt u /\ ACONV t u ==>
    ht_to_view t = ht_to_view u /\ typeof t = typeof u`,
  REWRITE_TAC[HT_WT] THEN MESON_TAC[ACONV_TYPE;HT_TO_VIEW_ALPHA]);;

let ht_lift_elim dbth h =
  let th = CONJ dbth h in
  try MATCH_MP HT_LIFT_EQ th with Failure _ ->
  MATCH_MP (REWRITE_RULE[ht_lift_db] dbth) h;;

let ht_lift_pair = DISCH_THEN (fun th ->
  let d,p = CONJ_PAIR th in
  STRIP_ASSUME_TAC (ht_lift_elim d (CONJUNCT1 p)) THEN
  STRIP_ASSUME_TAC (ht_lift_elim d (CONJUNCT1 (CONJUNCT2 p))) THEN
  STRIP_ASSUME_TAC (CONJUNCT2 (CONJUNCT2 p)));;

let HT_LIFT_TRANS = prove
 (`!ds facts db i j a b l u v r. ht_lift_db ds facts db /\
    ht_get db i a (l === u) /\ ht_get db j b (v === r) /\ ACONV u v ==>
    ht_direct_lift ds facts (TERM_UNION a b) (l === r)`,
  REPEAT GEN_TAC THEN ht_lift_pair THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`u:term`;`v:term`] HT_LIFT_MIDDLE) THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`r:term`] HT_LIFT_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`hs UNION hs':ht_view_tm->bool`;
    `ht_plain_eq (ht_decode_type (typeof l)) (ht_to_view l) (ht_to_view r)`] THEN
  ASM_SIMP_TAC[IMAGE_UNION;HT_IMAGE_UNION;HT_IMAGE_EQ;HT_VIEW_CODE_EQ;
               SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  MATCH_MP_TAC (ht_plain_rule 4) THEN EXISTS_TAC `ht_to_view v` THEN
  ASM_MESON_TAC[]);;

let HT_LIFT_EQMP = prove
 (`!ds facts db i j a b l p m. ht_lift_db ds facts db /\
    ht_get db i a (l === p) /\ ht_get db j b m /\ ACONV l m ==>
    ht_direct_lift ds facts (TERM_UNION a b) p`,
  REPEAT GEN_TAC THEN ht_lift_pair THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`l:term`;`m:term`] HT_LIFT_MIDDLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`hs UNION hs':ht_view_tm->bool`;`ht_to_view p`] THEN
  ASM_SIMP_TAC[IMAGE_UNION;HT_IMAGE_UNION;SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  MATCH_MP_TAC (ht_plain_rule 7) THEN EXISTS_TAC `ht_to_view m` THEN
  ASM_MESON_TAC[HT_PLAIN_BOOL]);;

let HT_LIFT_DEDUCT = prove
 (`!ds facts db i j a b l r. ht_lift_db ds facts db /\
    ht_get db i a l /\ ht_get db j b r ==>
    ht_direct_lift ds facts (TERM_UNION (FILTER ((~) o ACONV r) a) (FILTER ((~) o ACONV l) b)) (l === r)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    let d,p = CONJ_PAIR th in
    STRIP_ASSUME_TAC (ht_lift_elim d (CONJUNCT1 p)) THEN
    STRIP_ASSUME_TAC (ht_lift_elim d (CONJUNCT2 p))) THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`(hs DELETE ht_to_view r) UNION (hs' DELETE ht_to_view l)`;`ht_plain_eq HBoolT (ht_to_view l) (ht_to_view r)`] THEN
  ASM_SIMP_TAC[IMAGE_UNION;HT_IMAGE_UNION;SPEC `ds:ht_entry list` HT_TO_VIEW;
     HT_IMAGE_EQ;HT_VIEW_CODE_EQ;ht_encode_type;HT_IMAGE_DISCHARGE;
     MATCH_MP IMAGE_DELETE_INJ (MESON[HT_VIEW_CODE_INJ]
       `!x. x IN s /\ ht_view_code x = ht_view_code a ==> x = a`)] THEN
  MATCH_MP_TAC (ht_plain_rule 8) THEN ASM_REWRITE_TAC[]);;

let HT_LIFT_FUNCTION = prove
 (`!ds f x. ht_in_language ds f /\ ht_in_language ds x /\ ht_wt (Comb f x) ==>
       ht_decode_type (typeof f) =
         HFunT (ht_decode_type (typeof x)) (ht_decode_type (typeof (Comb f x))) /\
       ht_encode_type (ht_decode_type (typeof (Comb f x))) = typeof (Comb f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_type_ok (ht_arity ds) (typeof x) /\
                ht_type_ok (ht_arity ds) (typeof (Comb f x))` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_LANGUAGE_TYPE;ht_in_language;ht_wt]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC (SPECL [`ht_arity ds`;`typeof x`;`typeof (Comb f x)`] HT_PLAIN_ARROW) THEN
    ASM_REWRITE_TAC[typeof] THEN UNDISCH_TAC `ht_wt (Comb f x)` THEN
    REWRITE_TAC[ht_wt] THEN MESON_TAC[];
    ASM_MESON_TAC[HT_DECODE_OK]]);;

let HT_LIFT_COMB = prove
 (`!ds facts db i j a b f g x y. ht_lift_db ds facts db /\
    ht_get db i a (f === g) /\ ht_get db j b (x === y) /\ ht_wt (Comb f x) ==>
    ht_direct_lift ds facts (TERM_UNION a b) (Comb f x === Comb g y)`,
  REPEAT GEN_TAC THEN ht_lift_pair THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`f:term`;`x:term`] HT_LIFT_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`hs UNION hs':ht_view_tm->bool`;
    `ht_plain_eq (ht_decode_type (typeof (Comb f x)))
       (HVApp (ht_to_view f) (ht_to_view x)) (HVApp (ht_to_view g) (ht_to_view y))`] THEN
  ASM_SIMP_TAC[IMAGE_UNION;HT_IMAGE_UNION;HT_IMAGE_EQ;HT_VIEW_CODE_EQ;
               ht_localize;ht_view_code;SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  MATCH_MP_TAC (ht_plain_rule 5) THEN EXISTS_TAC `ht_decode_type (typeof x)` THEN
  ASM_MESON_TAC[]);;

let HT_LIFT_NOT_FREE = prove
 (`!h hs x a. ht_image h = IMAGE ht_view_code hs /\
   ~(EX (VFREE_IN (Var x (ht_encode_type a))) h)
   ==> !u. u IN hs ==> ~ht_view_free x a u`,
  REWRITE_TAC[ht_image;HT_LOCAL_ABS;GSYM ALL_MEM;GSYM HT_VIEW_CODE_FREE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_IMAGE]);;

let HT_LIFT_ABS = prove
 (`!ds facts db i h x a l r. ht_lift_db ds facts db /\
    ht_get db i h (l === r) /\ ht_type_ok (ht_arity ds) a /\
    ~(EX (VFREE_IN (Var (ht_user x) a)) h) ==>
    ht_direct_lift ds facts h (Abs (ht_user x) a l === Abs (ht_user x) a r)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC (ht_lift_elim (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th))) THEN
    STRIP_ASSUME_TAC (CONJUNCT2 (CONJUNCT2 th))) THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`r:term`] HT_LIFT_ORIGIN) THEN
  MP_TAC (SPECL [`ht_arity ds`;`a:type`] HT_DECODE_OK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
   [`hs:ht_view_tm->bool`;
    `ht_plain_eq (HFunT (ht_decode_type a) (ht_decode_type (typeof l)))
      (ht_plain_abs (ht_user x) (ht_decode_type a) (ht_to_view l))
      (ht_plain_abs (ht_user x) (ht_decode_type a) (ht_to_view r))`] THEN
  ASM_SIMP_TAC[HT_IMAGE_EQ;HT_VIEW_CODE_EQ;HT_VIEW_CODE_ABS;ht_encode_type;typeof;
               HT_LOCAL_BIND;SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  MATCH_MP_TAC (ht_plain_rule 6) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC HT_LIFT_NOT_FREE THEN EXISTS_TAC `h:term list` THEN ASM_REWRITE_TAC[]]);;
