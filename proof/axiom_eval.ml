(* Expose the semantic formula for each axiom when it is expressible
   in a prefix of a history satisfying the pinned declaration policy. *)
needs "../proof/pin_logic.ml";;

let ht_axiom_eval pins logic =
  let ax = rand(rator(rand(lhand(snd(dest_forall(concl pins)))))) in
  let eval = list_mk_comb(`ht_veval (u:ht_cosmos) d v []`,[mk_comb(`ht_plain_view`,ax)]) in
  let condition = list_mk_conj [
     `ht_universe_ok (u:ht_cosmos)`;
     `ht_realizes (u:ht_cosmos) i es ops c`;
     `ht_assigns (u:ht_cosmos) ops c rho d v`;
     lhand (concl(SPEC_ALL pins))] in
  let hyp = ASSUME condition in
  let ok,real,assigned,ctx = match CONJUNCTS hyp with
    [a;b;c;d;e] -> a,b,c,CONJ d e | _ -> failwith "axiom conditions" in
  let assumptions = ok::real::CONJUNCTS(MP (SPEC_ALL pins) ctx) in
  let apply th =
    let rule = SPEC_ALL th in
    MP rule (end_itlist CONJ (map (fun c -> find (fun f -> concl f = c) assumptions)
        (conjuncts(lhand(concl rule))))) in
  let assigns = REWRITE_RULE[ht_assigns;ht_const;HD] assigned in
  let result = CONV_RULE (RAND_CONV (REWRITE_CONV
    (assigns::o_THM::ht_sortof::ht_domain::map apply logic))) (HT_PIN_EVAL_CONV eval) in
  GEN_ALL(DISCH condition result);;

let HT_ETA_EVAL = ht_axiom_eval HT_ETA_PINS [HT_PIN_ALL];;
let HT_CHOICE_EVAL = ht_axiom_eval HT_CHOICE_PINS [HT_PIN_ALL;HT_PIN_IMP];;

let HT_UALL_TRUE = prove
 (`!(u:ht_cosmos) s f.
    ht_universe_ok u /\ ht_usmall u s /\ (!x. x IN s ==> f x = ht_bit u T) ==>
    ht_uapp u (ht_uall u s) (ht_ulam u s f) = ht_bit u T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`s:A->bool`;`f:A->A`;`\x:A. T`] HT_UALL_TEST) THEN
  ASM_SIMP_TAC[]);;

let HT_CHOICE_CODE = prove
 (`!(u:ht_cosmos) s p. ht_universe_ok u /\ ht_usmall u s /\
    p IN ht_uspace u s (ht_ubool u) ==>
    ht_uapp u (ht_uselect u s) p IN s /\
    ((?x. x IN s /\ ht_uapp u p x = ht_bit u T) ==>
       ht_uapp u p (ht_uapp u (ht_uselect u s) p) = ht_bit u T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_uselect] THEN
  ASM_SIMP_TAC ht_usimps THEN
  ASM_CASES_TAC `?x. x IN s /\ ht_uapp (u:ht_cosmos) p x = ht_bit u T` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM (ACCEPT_TAC o SELECT_RULE);
    SUBGOAL_THEN `?x:A. x IN s` (ACCEPT_TAC o SELECT_RULE) THEN
    REWRITE_TAC[MEMBER_NOT_EMPTY] THEN
    FIRST_ASSUM (MP_TAC o SPEC `s:A->bool` o CONJUNCT1 o REWRITE_RULE[ht_universe_ok]) THEN
    ASM_SIMP_TAC[]]);;

let ht_prove_axiom eval tac =
  let h,e = dest_imp(concl(SPEC_ALL eval)) in
  let goal = mk_imp(h,mk_eq(lhs e,`ht_bit (u:ht_cosmos) T`)) in
  GEN_ALL(prove(goal,DISCH_THEN (fun th ->
    SUBST1_TAC(MP (SPEC_ALL eval) th) THEN STRIP_ASSUME_TAC th) THEN tac));;

let HT_ETA_VALID = ht_prove_axiom HT_ETA_EVAL
 (MATCH_MP_TAC HT_UALL_TRUE THEN BETA_TAC THEN ASM_SIMP_TAC ht_usimps THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_domain (u:ht_cosmos) (rho "A")`;
      `ht_domain (u:ht_cosmos) (rho "B")`;`x:A`] HT_ETA_CODE) THEN
  ASM_SIMP_TAC ht_usimps THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC ht_usimps);;

let HT_CHOICE_VALID = ht_prove_axiom HT_CHOICE_EVAL
 (MATCH_MP_TAC HT_UALL_TRUE THEN BETA_TAC THEN ASM_SIMP_TAC ht_usimps THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_UALL_TRUE THEN BETA_TAC THEN ASM_SIMP_TAC ht_usimps THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_domain (u:ht_cosmos) (rho "A")`;`x:A`] HT_CHOICE_CODE) THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_domain (u:ht_cosmos) (rho "A")`;`x:A`] HT_UAPP_BOOL) THEN
  ASM_SIMP_TAC ht_usimps THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC (ht_uimp::ht_usimps) THEN ASM_MESON_TAC[]);;
