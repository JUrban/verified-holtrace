(* Combine each checked equation with exactly the earlier equations
   used in its proof. The result is a rewriting theorem for every
   semantic instance of the constant. *)
needs "../proof/truth_codes.ml";;

let ht_pin_justify eq deps target rules =
  let raw = SPEC_ALL eq and prior = map SPEC_ALL deps in
  let asm = list_mk_conj (setify (flat (map (conjuncts o lhand o concl) (raw::prior)))) in
  let facts = CONJUNCTS (ASSUME asm) in
  let apply th = MP th (end_itlist CONJ (map (fun c -> find (fun f -> concl f = c) facts)
    (conjuncts (lhand (concl th))))) in
  let proved = apply raw in
  let vars,body = strip_forall (concl proved) in
  let norm = prove(mk_imp(asm,list_mk_forall(vars,mk_eq(lhs body,target))),
     DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[proved] THEN
     REWRITE_TAC (ht_domain::map apply prior) THEN SIMP_TAC (rules @ facts @ ht_usimps)) in
  GEN_ALL norm;;

let HT_PIN_TRUE = ht_pin_justify HT_PIN_TRUE_EQ []
  `ht_bit (u:ht_cosmos) T` [HT_CODE_TRUE];;

let HT_PIN_ALL = ht_pin_justify HT_PIN_ALL_EQ [HT_PIN_TRUE]
  `ht_uall (u:ht_cosmos) (ht_domain u a)` [HT_CODE_ALL];;

let HT_PIN_AND = ht_pin_justify HT_PIN_AND_EQ [HT_PIN_TRUE]
  `ht_uand (u:ht_cosmos)` [REWRITE_RULE[ht_bpair;ht_ubin] HT_CODE_AND];;

let HT_PIN_IMP = ht_pin_justify HT_PIN_IMP_EQ [HT_PIN_AND]
  `ht_uimp (u:ht_cosmos)` [HT_CODE_IMP];;

let HT_PIN_EXISTS = ht_pin_justify HT_PIN_EXISTS_EQ [HT_PIN_ALL;HT_PIN_IMP]
  `ht_uexists (u:ht_cosmos) (ht_domain u a)` [HT_CODE_EXISTS];;

let HT_PIN_FALSE = ht_pin_justify HT_PIN_FALSE_EQ [HT_PIN_ALL]
  `ht_bit (u:ht_cosmos) F` [HT_CODE_FALSE];;

let HT_PIN_NOT = ht_pin_justify HT_PIN_NOT_EQ [HT_PIN_FALSE;HT_PIN_IMP]
  `ht_unot (u:ht_cosmos)` [HT_CODE_NOT];;
