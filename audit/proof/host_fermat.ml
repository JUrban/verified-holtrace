(* Read the closed statement back in ordinary HOL Light arithmetic.
   We choose a countable small domain for ind inside the supplied
   universe. The interpretation of num is fixed by the pinned subset. *)
needs "../proof/host_arithmetic.ml";;

let ht_host_eval =
  let term = `ht_veval (u:ht_cosmos)
     (ht_domain u o ht_sortof ops (\x:string. HBoolS:A ht_sort))
     (ht_defaults u ops c (\x:string. HBoolS:A ht_sort))
     [] (ht_plain_view ht_pflt_goal)` in
  let eq = (REWRITE_CONV[ht_pflt_goal] THENC HT_PIN_EVAL_CONV) term in
  ht_nat_code eq [ht_nat_bit0;ht_nat_bit1;ht_host_exp;ht_host_add;ht_host_le];;

let HT_HOST_GOAL =
  let p = `!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)` in
  let body = prove(mk_eq(rand(rhs(concl ht_host_eval)),p),REWRITE_TAC[NUMERAL]) in
  let value = TRANS ht_host_eval (AP_TERM `ht_bit (u:ht_cosmos)` body) in
  GEN_ALL(DISCH ht_host_hyp value);;

let HT_HOST_VALID = prove
 (`!(u:ht_cosmos) e es ops c.
    ht_host_context u e es ops c /\
    (!d v. ht_valuations u ops c d v ==>
           ht_veval u d v [] (ht_plain_view ht_pflt_goal) = ht_bit u T)
    ==> (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL (snd(chop_list 4 (snd(strip_comb(concl ht_host_assigns))))))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ht_valuations] THEN EXISTS_TAC `\x:string. HBoolS:A ht_sort` THEN
    ACCEPT_TAC ht_host_assigns;
    REWRITE_TAC[UNDISCH(SPEC_ALL HT_HOST_GOAL);
      MATCH_MP (SPEC_ALL HT_BIT_EQ) (hd ht_host_facts)]]);;

let HT_HOST_COUNTABLE = prove
 (`!(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    ?e:num->A. ht_emb u e /\ INFINITE(ht_carrier e)`,
  REWRITE_TAC[INFINITE_ENUMERATE_SUBSET;ht_emb] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `f:num->A` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [ht_universe_ok]) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `i:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET;HT_CARRIER_ALL] THEN MESON_TAC[HT_CARRIER_IN;NOT_IN_EMPTY];
    ASM_MESON_TAC[];
    EXISTS_TAC `f:num->A` THEN ASM_REWRITE_TAC[HT_CARRIER_IN]]);;

let HT_PFLT_ARITH = prove
 (`!es. ht_pflt_result es ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC (MATCH_MP HT_HOST_COUNTABLE th)) THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_carrier (e:num->A)`;`es:ht_plain_entry list`] HT_PFLT_MODEL) THEN
  ASM_SIMP_TAC[HT_EMB_SMALL] THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL [`u:ht_cosmos`;`e:num->A`;`es:ht_plain_entry list`;
    `ops:num->(A ht_sort)list->A->bool`;`c:string->A ht_sort->A`] HT_HOST_VALID) THEN
  ASM_REWRITE_TAC[ht_host_context] THEN ASM_MESON_TAC[HT_PFLT_VALID]);;

let HT_FLT_CHECK_ARITH = prove
 (`!bs ds. ht_flt_check bs = SOME ds ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ACCEPT_TAC (MATCH_MP HT_PFLT_ARITH (MATCH_MP HT_FLT_CHECK_PLAIN th))));;
