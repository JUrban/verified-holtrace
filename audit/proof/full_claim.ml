(* The archive only contains checked sequents. The A rule must find a
   witness here before entering its new type and the two constants. *)
needs "../proof/full_parse.ml";;

let ht_request_INDUCT,ht_request_RECURSION = define_type
 "ht_request = HIdle | HOrdinary ht_rule | HIntroduce ht_entry term | HPostulate term";;

let ht_full_db = new_definition
 `ht_full_db policy ds db <=> ALL (\q. ht_xproof policy ds (FST q) (SND q)) db`;;

let HT_FULL_GET = prove
 (`!policy ds db i h p. ht_full_db policy ds db /\ ht_get db i h p
    ==> ht_xproof policy ds h p`,
  REWRITE_TAC[ht_full_db;GSYM ALL_EL;ht_get] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[]);;

let HT_FULL_WEAKEN = prove
 (`!policy d ds db. ht_theory policy (CONS d ds) /\ ht_full_db policy ds db
    ==> ht_full_db policy (CONS d ds) db`,
  REWRITE_TAC[ht_full_db;GSYM ALL_MEM] THEN MESON_TAC[HT_THEORY_STEP]);;

let ht_full_claim = new_recursive_definition ht_request_RECURSION
 `(ht_full_claim policy ds db HIdle k q <=> F) /\
  (ht_full_claim policy ds db (HOrdinary r) k q <=>
       ht_admissible ds r /\ ht_set_step r db (k,q)) /\
  (ht_full_claim policy ds db (HIntroduce d p) k q <=>
       MEM d ds /\ MEM p (ht_entry_facts d) /\ ht_matches ([],p) (k,q)) /\
  (ht_full_claim policy ds db (HPostulate p) k q <=>
       policy p /\ k = [] /\ q = p /\ ht_wt p /\ typeof p = Bool)`;;

let HT_FULL_CLAIM = prove
 (`!policy ds db req k q.
    ht_theory policy ds /\ ht_full_db policy ds db /\
    ALL (ht_in_language ds) (CONS q k) /\ ht_full_claim policy ds db req k q
    ==> ht_xproof policy ds k q`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `req:ht_request` (cases "ht_request")) THEN
  REWRITE_TAC[ht_full_claim;HT_SET_STEP] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`a:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_THEORY_SIGNATURE;HT_FULL_GET];
    MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    ASM_MESON_TAC[HT_THEORY_SIGNATURE];
    ASM_MESON_TAC[el 0 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES));
                  HT_THEORY_SIGNATURE;ALL]]);;

let ht_subset_test = new_recursive_definition ht_entry_RECURSION
 `(ht_subset_test ds db i (HDefine name rhs) <=> F) /\
  (ht_subset_test ds db i (HSubset name k a r vs p) <=>
     ht_bind (ht_lookup db i) (\hp.
     ht_bind (ht_app (SND hp)) (\fw.
       SOME(FST hp = [] /\ FST fw = p /\ ht_in_language ds (SND fw) /\
            ht_wt (SND fw) /\ typeof (SND fw) = domain (typeof p)))) = SOME T)`;;

let HT_SUBSET_TEST = prove
 (`!policy ds db i d. ht_full_db policy ds db /\ ht_subset_test ds db i d
      ==> ht_inhabited policy ds d`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_subset_test;HT_BIND;HT_LOOKUP;HT_APP;EXISTS_PAIR_THM;
              option_INJ;ht_inhabited] THEN
  MESON_TAC[HT_FULL_GET]);;
