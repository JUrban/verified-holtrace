(* The pinned INFINITY_AX is interpreted using an explicitly supplied
   infinite small domain for individuals. *)
needs "../proof/axiom_eval.ml";;

let ht_uinj = new_definition
 `ht_uinj (u:ht_cosmos) s t =
   ht_ulam u (ht_uspace u s t)
    (\f. ht_bit u (!x. x IN s ==> !y. y IN s ==>
        ht_uapp u f x = ht_uapp u f y ==> x = y))`;;

let ht_usurj = new_definition
 `ht_usurj (u:ht_cosmos) s t =
   ht_ulam u (ht_uspace u s t)
    (\f. ht_bit u (!y. y IN t ==> ?x. x IN s /\ y = ht_uapp u f x))`;;

let HT_CODE_INJ = prove
 (`!(u:ht_cosmos) s t. ht_universe_ok u /\ ht_usmall u s /\ ht_usmall u t ==>
    ht_ulam u (ht_uspace u s t)
     (\f. ht_uapp u (ht_uall u s) (ht_ulam u s
        (\x. ht_uapp u (ht_uall u s) (ht_ulam u s
          (\y. ht_uapp u (ht_uapp u (ht_uimp u)
            (ht_uapp u (ht_uapp u (ht_uequal u t) (ht_uapp u f x)) (ht_uapp u f y)))
            (ht_uapp u (ht_uapp u (ht_uequal u s) x) y)))))) = ht_uinj u s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_uinj] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC ht_usimps THEN
  X_GEN_TAC `f:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> ht_uapp (u:ht_cosmos) f x IN t` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_UAPP_IN];ALL_TAC] THEN
  MATCH_MP_TAC HT_UALL_TEST THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_UALL_TEST THEN BETA_TAC THEN
  ASM_SIMP_TAC (ht_uimp::ht_usimps));;

let HT_CODE_SURJ = prove
 (`!(u:ht_cosmos) s t. ht_universe_ok u /\ ht_usmall u s /\ ht_usmall u t ==>
    ht_ulam u (ht_uspace u s t)
     (\f. ht_uapp u (ht_uall u t) (ht_ulam u t
        (\y. ht_uapp u (ht_uexists u s) (ht_ulam u s
          (\x. ht_uapp u (ht_uapp u (ht_uequal u t) y) (ht_uapp u f x)))))) =
    ht_usurj u s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_usurj] THEN
  MATCH_MP_TAC HT_ULAM_EXT THEN ASM_SIMP_TAC ht_usimps THEN
  X_GEN_TAC `f:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> ht_uapp (u:ht_cosmos) f x IN t` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_UAPP_IN];ALL_TAC] THEN
  MATCH_MP_TAC HT_UALL_TEST THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_UEXISTS_TEST THEN BETA_TAC THEN
  ASM_SIMP_TAC ht_usimps);;

let HT_PIN_INJ = ht_pin_justify HT_PIN_INJ_EQ [HT_PIN_ALL;HT_PIN_IMP]
  `ht_uinj (u:ht_cosmos) (ht_domain u a) (ht_domain u b)` [HT_CODE_INJ];;
let HT_PIN_SURJ = ht_pin_justify HT_PIN_SURJ_EQ [HT_PIN_ALL;HT_PIN_EXISTS]
  `ht_usurj (u:ht_cosmos) (ht_domain u a) (ht_domain u b)` [HT_CODE_SURJ];;

let HT_INF_EVAL = ht_axiom_eval HT_INFINITY_PINS
 [HT_PIN_EXISTS;HT_PIN_AND;HT_PIN_NOT;HT_PIN_INJ;HT_PIN_SURJ];;

let HT_SHIFT_INJECTION = prove
 (`!s:A->bool. INFINITE s ==>
     ?f. (!x. x IN s ==> f x IN s) /\
         (!x y. f x = f y ==> x = y) /\ (?z. z IN s /\ !x. ~(z = f x))`,
  REWRITE_TAC[INFINITE_ENUMERATE_SUBSET] THEN GEN_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `r:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?g:A->A. !x. (!n. x = r n ==> g x = r (SUC n)) /\
                      ((~(?n:num. x = r n)) ==> g x = x)` MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
    ASM_CASES_TAC `?n:num. (x:A) = r n` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM (X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
      EXISTS_TAC `r (SUC n):A` THEN ASM_MESON_TAC[];ASM_MESON_TAC[]];
    DISCH_THEN (X_CHOOSE_THEN `f:A->A` ASSUME_TAC)] THEN
  EXISTS_TAC `f:A->A` THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN ASM_CASES_TAC `?n:num. (x:A) = r n` THEN
    ASM_CASES_TAC `?n:num. (y:A) = r n` THEN ASM_MESON_TAC[SUC_INJ];
    EXISTS_TAC `r 0:A` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    ASM_CASES_TAC `?n:num. (x:A) = r n` THENL
     [FIRST_X_ASSUM (X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
      SUBGOAL_THEN `(f:A->A) x = r (SUC n)` SUBST1_TAC THEN ASM_MESON_TAC[NOT_SUC];
      ASM_MESON_TAC[]]]);;

let HT_INFINITY_WITNESS = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u /\ ht_usmall u s /\ INFINITE s ==>
     ?w. w IN ht_uspace u s s /\
         ht_uapp u (ht_uinj u s s) w = ht_bit u T /\
         ht_uapp u (ht_usurj u s s) w = ht_bit u F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC o MATCH_MP HT_SHIFT_INJECTION) THEN
  EXISTS_TAC `ht_ulam (u:ht_cosmos) s f` THEN
  SUBGOAL_THEN `ht_ulam (u:ht_cosmos) s f IN ht_uspace u s s` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_USPACE_IN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC (ht_uinj::ht_usurj::ht_usimps) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN (MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN ASM_MESON_TAC[HT_UAPP]);;

let HT_INFINITY_CODE = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u /\ ht_usmall u s /\ INFINITE s ==>
    ht_uapp u (ht_uexists u (ht_uspace u s s))
     (ht_ulam u (ht_uspace u s s)
      (\x. ht_uapp u (ht_uapp u (ht_uand u) (ht_uapp u (ht_uinj u s s) x))
         (ht_uapp u (ht_unot u) (ht_uapp u (ht_usurj u s s) x)))) = ht_bit u T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_uspace (u:ht_cosmos) s s`;
    `\x:A. ht_uapp (u:ht_cosmos) (ht_uapp u (ht_uand u) (ht_uapp u (ht_uinj u s s) x))
         (ht_uapp u (ht_unot u) (ht_uapp u (ht_usurj u s s) x))`] HT_UEXISTS_LAM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC (ht_uand::ht_unot::ht_uinj::ht_usurj::ht_usimps);
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[HT_BIT_EQ] THEN
    MP_TAC (SPECL [`u:ht_cosmos`;`s:A->bool`] HT_INFINITY_WITNESS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC (ht_uand::ht_unot::ht_usimps)]);;

let HT_INFINITY_VALID =
  let h,e = dest_imp(concl(SPEC_ALL HT_INF_EVAL)) in
  let assumptions = mk_conj(`ht_usmall (u:ht_cosmos) i /\ INFINITE (i:A->bool)`,h) in
  GEN_ALL(prove(mk_imp(assumptions,mk_eq(lhs e,`ht_bit (u:ht_cosmos) T`)),
    DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
      SUBST1_TAC(MP (SPEC_ALL HT_INF_EVAL) th) THEN STRIP_ASSUME_TAC th)) THEN
    UNDISCH_THEN `ht_realizes (u:ht_cosmos) i es ops c`
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_realizes]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_INFINITY_CODE THEN ASM_REWRITE_TAC[]));;
