(* The pinned subset has exactly the iterates of the chosen successor
   as elements. Derive the denotations of _0 and SUC through the actual
   abstraction and representation constants of that subset. *)
needs "../proof/host_ind.ml";;

let HT_HOST_SUBSET = prove
 (`!(u:ht_cosmos) (e:num->A).
    ht_universe_ok u /\ ht_emb u e ==>
    ht_usubset u (ht_carrier e)
      (ht_fmap u e (ht_bit u) (\x. ?n. x = ht_orbit (ht_ind_fn u e) (ht_ind_root u e) n))
       = ht_carrier (ht_ncode u e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXTENSION;ht_usubset;IN_ELIM_THM] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[HT_CARRIER]) MP_TAC) THEN
    DISCH_TAC THEN DISCH_THEN (X_CHOOSE_THEN `x:num` (SUBST_ALL_TAC o SYM)) THEN
    FIRST_X_ASSUM (MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[HT_FMAP_APPLY;HT_BIT_EQ;HT_CARRIER;ht_ncode] THEN MESON_TAC[];
    REWRITE_TAC[HT_CARRIER;ht_ncode] THEN
    DISCH_THEN (X_CHOOSE_THEN `n:num` (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[HT_FMAP_APPLY;HT_BIT_EQ] THEN MESON_TAC[]]);;

let ht_num_entry =
  find (fun d -> let head,args = strip_comb d in
    head = `HPSubset` && hd args = mk_string "num")
    (dest_list(rhs(concl ht_pflt_plan)));;

let ht_host_assigns,ht_host_entry =
  let real = REWRITE_RULE[ht_realizes] (last ht_host_facts) in
  let rho = `\x:string. HBoolS:A ht_sort` in
  let assign = MP (SPECL [`u:ht_cosmos`;`ops:num->(A ht_sort)list->A->bool`;
      `c:string->A ht_sort->A`;rho] HT_DEFAULTS) (CONJ (hd ht_host_facts) (CONJUNCT1 real)) in
  let args = tl(snd(strip_comb(concl assign))) in
  let value = MP (SPECL args (CONJUNCT2 (CONJUNCT2 real)))
      (CONJ (SPECL [`es:ht_plain_entry list`;hd args;hd(tl args)] HT_KEEPS_REFL) assign) in
  assign,(fun d -> MP (SPEC d value) (ht_host_member d));;

let ht_num_realized =
  let raw = REWRITE_RULE [ht_uentry;LET_DEF;LET_END_DEF;MAP;ht_plain_view;
    ht_veval;ht_defaults;FST;SND;ht_sortof;ht_domain;o_THM;
    REWRITE_RULE[ht_const;HD] HT_WORLD_NAME;HT_WORLD_NAME;ht_num_rep_code]
    (ht_host_entry ht_num_entry) in
  SIMP_RULE (ht_host_zero::HT_HOST_SUBSET::HT_EMB_SMALL::ht_host_facts) raw;;

let ht_num_domain = el 1 (CONJUNCTS ht_num_realized);;

let ht_nat_raw name =
  let facts = [ht_host_zero;HT_EMB_SMALL;ht_suc_code;ht_zero_code] @
              ht_host_facts @ CONJUNCTS ht_num_realized in
  CONV_RULE (RAND_CONV (SIMP_CONV facts)) (ht_host_rule (ht_pin_at name));;

let HT_NCODE_ZERO = prove
 (`!(u:ht_cosmos) (e:num->A). e (ht_ind_root u e) = ht_ncode u e 0`,
  REWRITE_TAC[ht_ncode;ht_orbit]);;

let HT_NCODE_STEP = prove
 (`!(u:ht_cosmos) (e:num->A) n.
     ht_universe_ok u /\ ht_emb u e ==>
     ht_uapp u (ht_fmap u e e (ht_ind_fn u e)) (ht_ncode u e n) = ht_ncode u e (SUC n)`,
  SIMP_TAC[ht_ncode;ht_orbit;HT_FMAP_APPLY]);;

let HT_NCODE_ABS = prove
 (`!(u:ht_cosmos) (e:num->A) n.
     ht_universe_ok u /\ ht_emb u e ==>
     ht_uapp u (ht_uabs u (ht_carrier e) (ht_carrier (ht_ncode u e))) (ht_ncode u e n) =
     ht_ncode u e n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ncode (u:ht_cosmos) e n IN ht_carrier (e:num->A)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_ncode;HT_CARRIER_IN];ALL_TAC] THEN
  ASM_SIMP_TAC[ht_uabs;HT_UAPP;HT_EMB_SMALL;HT_CARRIER_IN]);;

let HT_NCODE_SUC = prove
 (`!(u:ht_cosmos) (e:num->A).
    ht_universe_ok u /\ ht_emb u e ==>
    ht_ulam u (ht_carrier (ht_ncode u e))
      (\x. ht_uapp u (ht_uabs u (ht_carrier e) (ht_carrier (ht_ncode u e)))
           (ht_uapp u (ht_fmap u e e (ht_ind_fn u e))
           (ht_uapp u (ht_urep u (ht_carrier (ht_ncode u e))) x))) =
    ht_fmap u (ht_ncode u e) (ht_ncode u e) SUC`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FMAP_LAMBDA THEN
  ASM_SIMP_TAC[ht_urep;HT_UAPP;HT_EMB_SMALL;HT_EMB_NUM;HT_CARRIER_IN;HT_NCODE_STEP;HT_NCODE_ABS]);;

let ht_nat_zero = SIMP_RULE (HT_NCODE_ZERO::HT_NCODE_ABS::ht_host_facts) (ht_nat_raw "_0");;
let ht_nat_suc = SIMP_RULE (HT_NCODE_SUC::ht_host_facts) (ht_nat_raw "SUC");;
let ht_nat_num = CONV_RULE (RAND_CONV (ht_lift_conv (HT_EMB_NUM::ht_host_facts)))
                           (ht_nat_raw "NUMERAL");;

let HT_HOST_ZERO = GEN_ALL(DISCH ht_host_hyp ht_nat_zero);;
let HT_HOST_SUC = GEN_ALL(DISCH ht_host_hyp ht_nat_suc);;
let HT_HOST_NUMERAL = GEN_ALL(DISCH ht_host_hyp ht_nat_num);;
