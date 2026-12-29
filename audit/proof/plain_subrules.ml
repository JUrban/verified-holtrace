(* The substitutions stored in instructions are arbitrary lists. Keep
   order and repeated keys in the translation, including identity maps. *)
needs "../proof/plain_binary.ml";;

let HT_LIFT_TYS = prove
 (`!ds tys. ALL (\p. ht_type_ok (ht_arity ds) (FST p)) tys /\
     (!s t. MEM (t,s) tys ==> ?x. s = Tyvar x) ==>
     ?sub. ht_encode_sub sub = tys /\ ALL (\p. ht_plain_ok (ht_arity ds) (FST p)) sub`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `[]:(ht_plain_type#string)list` THEN
    REWRITE_TAC[ht_encode_sub;MAP;ALL]; ALL_TAC] THEN
  STRUCT_CASES_TAC (ISPEC `h:type#type` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[ALL;MEM;PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_THEN `sub:(ht_plain_type#string)list` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `?v. y = Tyvar v` (X_CHOOSE_THEN `v:string` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `CONS (ht_decode_type x,v:string) sub` THEN
  MP_TAC (SPECL [`ht_arity ds`;`x:type`] HT_DECODE_OK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_encode_sub]) THEN ASM_REWRITE_TAC[ht_encode_sub;MAP;ALL]);;

let HT_LIFT_SUBS = prove
 (`!ds sub. ht_signature ds /\ ALL (\p. ht_user_var (SND p)) sub /\
     ALL (ht_in_language ds) (MAP FST sub) /\
     (!s t. MEM (t,s) sub ==> ?x ty. s = Var x ty /\ t has_type ty) ==>
     ?ss. ht_encode_vsub ss = sub /\ ht_plain_replacements (ht_arity ds) (ht_plain_symbol ds) ss`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `[]:(ht_plain_tm#ht_plain_tm)list` THEN
    REWRITE_TAC[ht_encode_vsub;MAP;ht_plain_replacements;MEM]; ALL_TAC] THEN
  STRUCT_CASES_TAC (ISPEC `h:term#term` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[MAP;ALL;MEM;PAIR_EQ;GSYM HT_HAS_TYPE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_HAS_TYPE]; DISCH_THEN(X_CHOOSE_THEN `ss:(ht_plain_tm#ht_plain_tm)list` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `?v. y = Var (ht_user v) (typeof x) /\ ht_wt x`
   (X_CHOOSE_THEN `v:string` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[HT_USER_VAR]; ALL_TAC] THEN
  EXISTS_TAC `CONS (ht_decode_tm x,HVarM (ht_user v) (ht_decode_type (typeof x))) ss` THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`x:term`] HT_LIFT_ORIGIN) THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`x:term`] HT_ENCODE_TM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_encode_vsub]) THEN ASM_REWRITE_TAC[ht_encode_vsub;MAP;ht_encode_tm];
    REWRITE_TAC[ht_plain_replacements;MEM;PAIR_EQ] THEN
    ASM_MESON_TAC[HT_LIFT_TERM;ht_plain_replacements]]);;

let HT_LIFT_IMAGES = prove
 (`(!a sub. ht_image (MAP (VSUBST sub) a) = IMAGE (ht_lreplace (ht_limage sub)) (ht_image a)) /\
   (!a tys. ht_image (MAP (INST tys) a) = IMAGE (ht_linst tys) (ht_image a)) /\
   (!s h. IMAGE ht_view_code (IMAGE (ht_view_subst s) h) =
          IMAGE (ht_lreplace (ht_limage (ht_encode_vsub s))) (IMAGE ht_view_code h)) /\
   (!s h. IMAGE ht_view_code (IMAGE (ht_view_inst s) h) =
          IMAGE (ht_linst (ht_encode_sub s)) (IMAGE ht_view_code h))`,
  REWRITE_TAC[ht_image;HT_LOCAL_MAP;SET_OF_LIST_MAP;GSYM IMAGE_o] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM;o_THM;HT_VIEW_CODE_SUBST;HT_VIEW_CODE_INST]);;

let HT_LIFT_INST = prove
 (`!ds facts db i a l sub. ht_lift_db ds facts db /\ ht_get db i a l /\
     ht_signature ds /\ ALL (\p. ht_user_var (SND p)) sub /\
     ALL (ht_in_language ds) (MAP FST sub) /\
     (!s t. MEM (t,s) sub ==> ?x ty. s = Var x ty /\ t has_type ty) ==>
    ht_direct_lift ds facts (MAP (VSUBST sub) a) (VSUBST sub l)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC (ht_lift_elim (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th))) THEN
    STRIP_ASSUME_TAC (MATCH_MP HT_LIFT_SUBS (CONJUNCT2 (CONJUNCT2 th)))) THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
    [`IMAGE (ht_view_subst ss) hs`;`ht_view_subst ss (ht_to_view l)`] THEN
  ASM_SIMP_TAC[HT_LIFT_IMAGES;HT_LOCAL_VSUBST;HT_VIEW_CODE_SUBST;SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  MATCH_MP_TAC (ht_plain_rule 9) THEN ASM_REWRITE_TAC[]);;

let HT_LIFT_TYPE = prove
 (`!ds facts db i a l tys. ht_lift_db ds facts db /\ ht_get db i a l /\
    ALL (\p. ht_type_ok (ht_arity ds) (FST p)) tys /\
    (!s t. MEM (t,s) tys ==> ?x. s = Tyvar x) ==>
    ht_direct_lift ds facts (MAP (INST tys) a) (INST tys l)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC (ht_lift_elim (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th))) THEN
    STRIP_ASSUME_TAC (MATCH_MP HT_LIFT_TYS (CONJUNCT2 (CONJUNCT2 th)))) THEN
  REWRITE_TAC[ht_direct_lift] THEN MAP_EVERY EXISTS_TAC
    [`IMAGE (ht_view_inst sub) hs`;`ht_view_inst sub (ht_to_view l)`] THEN
  ASM_SIMP_TAC[HT_LIFT_IMAGES;HT_LOCAL_INST;HT_VIEW_CODE_INST;SPEC `ds:ht_entry list` HT_TO_VIEW] THEN
  MATCH_MP_TAC (ht_plain_rule 10) THEN ASM_REWRITE_TAC[]);;

let HT_LIFT_STEP = prove
 (`!r ds facts db h p. ht_signature ds /\ ht_admissible ds r /\
    ht_lift_db ds facts db /\ ht_step r db h p ==> ht_direct_lift ds facts h p`,
  MATCH_MP_TAC ht_rule_INDUCT THEN
  REWRITE_TAC[ht_admissible;ht_named_permitted;ht_arguments;ht_legal_types;
    injectivity "ht_rule";distinctness "ht_rule";ALL;ALL_APPEND;ht_step;GSYM HT_WT] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[HT_LIFT_REFL];
    ASM_MESON_TAC[HT_LIFT_ASSUME;HT_HAS_TYPE];
    UNDISCH_TAC `ht_in_language ds a` THEN ASM_REWRITE_TAC[ht_in_language] THEN ASM_MESON_TAC[HT_LIFT_BETA];
    ASM_MESON_TAC[HT_LIFT_TRANS];
    ASM_MESON_TAC[HT_LIFT_COMB];
    UNDISCH_TAC `ht_in_language ds a0` THEN UNDISCH_TAC `ht_user_var a0` THEN
    UNDISCH_TAC `~EX (VFREE_IN a0) h` THEN ASM_REWRITE_TAC[ht_in_language;HT_USER_VAR] THEN ASM_MESON_TAC[HT_LIFT_ABS];
    ASM_MESON_TAC[HT_LIFT_EQMP];
    ASM_MESON_TAC[HT_LIFT_DEDUCT];
    MATCH_MP_TAC HT_LIFT_INST THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[HT_LIFT_TYPE]]);;
