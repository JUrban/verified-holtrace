(* The adapter supplies three independent word vectors. Even a match
   with the final goal is insufficient if none encodes the claimed fact. *)
needs "../../proof/axiom_call.ml";;

let ht_xa_allow = new_definition
 `ht_xa_allow (axs:num->int64#int16 list) p <=>
    ?k. k < 3 /\ MAP val (SND(axs k)) = ht_expected_term p`;;

let ht_xa_vectors = new_definition
 `ht_xa_vectors (axs:num->int64#int16 list) =
    MAP (\k. MAP val (SND(axs k))) [0;1;2]`;;

let ht_xa_set = new_definition
 `ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms s <=>
    !k. k < 3 ==> ht_xa_ready pc entry stack ctx (ht_xa_desc ctx k) nb tb mb
                             (FST(axs k)) (SND(axs k)) names types nodes tms s`;;

let HT_XA_TRANS = prove
 (`!stack s t u. ht_oc_saved stack s t /\ ht_oc_saved stack t u ==> ht_oc_saved stack s u`,
  REWRITE_TAC[ht_oc_saved;ht_protected;ht_claim_regs] THEN MESON_TAC[]);;

let HT_XA_MOVE = prove
 (`!pc entry stack ctx nb tb mb axs names types nodes tms s t.
    ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms s /\
    ht_oc_saved stack s t ==>
    ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms t /\
    read RBX t = read RBX s`,
  REWRITE_TAC[ht_xa_set;ht_oc_saved;ht_claim_regs] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[ht_xa_ready] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `u:x86state`) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN ASM_SIMP_TAC[ht_protected];
    ASM_REWRITE_TAC[]]);;

let ht_xa_choose_spec =
 `!pc entry stack ctx nb tb mb axs names types nodes tms i p.
    i < LENGTH tms /\ ht_slot tms i p ==>
    ensures x86
     (\s. ht_xa_set pc entry stack ctx nb tb mb axs names types nodes tms s /\
          read RIP s = word(pc+3494) /\ read RSP s = stack /\ read RBX s = ctx /\ read RAX s = word i)
     (\s. read RSP s = stack /\ read R14 s = word i /\
          (read RIP s = word(pc+3573) \/ read RIP s = word(pc+3560) /\ ht_xa_allow axs p))
     (ht_oc_saved stack)`;;

let HT_XA_CHOOSE = prove
 (ht_xa_choose_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let axs = `axs:num->int64#int16 list` in
  let one k from_state to_state =
    let j = mk_small_numeral k in
    let row = mk_comb(axs,j) in
    let args = [`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`nb:int64`;`tb:int64`;`mb:int64`;
       mk_icomb(`FST`,row);mk_icomb(`SND`,row);`names:num->string->bool`;`types:num->type->bool`;
       `nodes:num->term->bool`;`tms:term list`;`i:num`;j;`p:term`] in
    MP_TAC(REWRITE_RULE[ARITH] (SPECL args HT_XA_COMPARE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ARITH] (SPEC j (REWRITE_RULE[ht_xa_set]
        (check (fun th -> fst(strip_comb(concl th)) = `ht_xa_set` && rand(concl th) = from_state) h))))) THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC to_state THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
       STRIP_ASSUME_TAC(MATCH_MP HT_XA_MOVE (CONJ g
         (check (fun th -> rand(concl th) = to_state) h))))) THEN
    (if k = 0 then ALL_TAC else
      FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g -> ASSUME_TAC(MATCH_MP HT_XA_TRANS
        (CONJ (check (fun th -> rand(rator(concl th)) = `s:x86state`) g)
          (check (fun th -> rand(concl th) = to_state) h)))))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THENL
     [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
      DISJ2_TAC THEN REWRITE_TAC[ht_xa_allow] THEN EXISTS_TAC j THEN ASM_REWRITE_TAC[ARITH]] in
  one 0 `s:x86state` `t:x86state` THEN
  one 1 `t:x86state` `u:x86state` THEN
  one 2 `u:x86state` `v:x86state` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;
