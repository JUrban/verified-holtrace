(* The archive contains only published sequents. Installing a definition
   extends the signature immediately, independently of any later claim. *)
needs "../proof/opaque_rules.ml";;
needs "../proof/projected.ml";;

let ht_established = new_definition
 `ht_established env db <=> ALL (\q. ht_proves env (FST q) (SND q)) db`;;

let HT_ESTABLISHED_GET = prove
 (`!env db i h p. ht_established env db /\ ht_get db i h p ==> ht_proves env h p`,
  REWRITE_TAC[ht_established;GSYM ALL_EL;ht_get] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]);;

let HT_ESTABLISHED_WEAKEN = prove
 (`!env db name rhs. ht_established env db /\ ht_intro env name rhs ==>
    ht_established (CONS (name,rhs) env) db`,
  REWRITE_TAC[ht_established;GSYM ALL_MEM] THEN MESON_TAC[HT_PROVES_WEAKEN]);;

let HT_ESTABLISHED_RULE = prove
 (`!env db r k q.
    ht_history env /\ ht_established env db /\ ht_legal env r /\
    ALL (ht_in_scope env) (CONS q k) /\ ht_projected r db k q
    ==> ht_established env (CONS (k,q) db)`,
  REWRITE_TAC[HT_PROJECTED;HT_SET_STEP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_established;ALL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (CONJUNCT2 ht_proves_RULES) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ESTABLISHED_GET];
    ASM_REWRITE_TAC[GSYM ht_established]]);;

let HT_ESTABLISHED_DEF = prove
 (`!env db name rhs k q.
    ht_history env /\ ht_established env db /\ ht_origin env name = SOME rhs /\
    ALL (ht_in_scope env) (CONS q k) /\ ht_matches ([],ht_defeq name rhs) (k,q)
    ==> ht_established env (CONS (k,q) db)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_established;ALL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1 ht_proves_RULES) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[GSYM ht_established]]);;

let HT_ESTABLISHED_EMPTY = prove
 (`!h p. ht_proves [] h p ==> ht_derives h p`,
  SUBGOAL_THEN `!env h p. ht_proves env h p ==> env = [] ==> ht_derives h p`
   (fun h -> MESON_TAC[h]) THEN
  MATCH_MP_TAC ht_proves_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_origin;option_DISTINCT]) THEN
  ASM_MESON_TAC[ht_derives_RULES]);;
