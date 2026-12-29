(* The parameter is a set of candidate closed statements. The final
   theorem constrains every member by its typed syntax and dependencies.
   Keeping this parameter explicit also covers the empty policy. *)
needs "../proof/opaque_rules.ml";;

let ht_from_RULES,ht_from_INDUCT,ht_from_CASES = new_inductive_definition
 `(!env p. ht_history env /\ allowed p /\ ht_in_scope env p /\
          ht_wt p /\ typeof p = Bool ==> ht_from allowed env [] p) /\
  (!env name rhs k q.
     ht_history env /\ ht_origin env name = SOME rhs /\
     ht_matches ([],ht_defeq name rhs) (k,q) /\ ALL (ht_in_scope env) (CONS q k)
     ==> ht_from allowed env k q) /\
  (!env db r h p k q.
     ht_history env /\ ht_legal env r /\
     (!i a b. ht_get db i a b ==> ht_from allowed env a b) /\
     ht_step r db h p /\ ht_matches (h,p) (k,q) /\ ALL (ht_in_scope env) (CONS q k)
     ==> ht_from allowed env k q)`;;

let HT_FROM_FORMED = prove
 (`!allowed env h p. ht_from allowed env h p ==>
     ht_history env /\ ALL (ht_in_scope env) (CONS p h) /\
     ALL (\t. t has_type Bool) (CONS p h) /\ ht_unique_hyps h`,
  GEN_TAC THEN MATCH_MP_TAC ht_from_INDUCT THEN
  REWRITE_TAC[ht_matches;HT_HAS_TYPE;ALL] THEN MESON_TAC[ht_unique_hyps]);;

let HT_FROM_WEAKEN = prove
 (`!allowed env h p. ht_from allowed env h p ==> !name rhs.
     ht_intro env name rhs ==> ht_from allowed (CONS (name,rhs) env) h p`,
  GEN_TAC THEN MATCH_MP_TAC ht_from_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    ASSUME_TAC h THEN ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_intro] h))) THENL
   [MATCH_MP_TAC (CONJUNCT1 (SPEC `allowed:term->bool` ht_from_RULES)) THEN
    ASM_SIMP_TAC[ht_history;HT_SCOPE_WEAKEN];
    MATCH_MP_TAC (CONJUNCT1(CONJUNCT2 (SPEC `allowed:term->bool` ht_from_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN
    ASM_SIMP_TAC[ht_history;HT_OLD_ORIGIN;HT_SCOPE_LIST];
    MATCH_MP_TAC (CONJUNCT2(CONJUNCT2 (SPEC `allowed:term->bool` ht_from_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_SIMP_TAC[ht_history;HT_LEGAL_WEAKEN;HT_SCOPE_LIST] THEN ASM_MESON_TAC[]]);;

let HT_FROM_MONO = prove
 (`!allowed more. (!p. allowed p ==> more p) ==>
    !env h p. ht_from allowed env h p ==> ht_from more env h p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_from_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (el 0 (CONJUNCTS (SPEC `more:term->bool` ht_from_RULES))) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC `more:term->bool` ht_from_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `more:term->bool` ht_from_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_FROM_NONE = prove
 (`!env h p. ht_from (\p. F) env h p ==> ht_proves env h p`,
  MATCH_MP_TAC ht_from_INDUCT THEN REWRITE_TAC[] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1 ht_proves_RULES) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (CONJUNCT2 ht_proves_RULES) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_FROM_EMPTY = prove
 (`!env h p. ht_from (\p. F) env h p <=> ht_proves env h p`,
  ONCE_REWRITE_TAC[TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN CONJ_TAC THENL [MESON_TAC[HT_FROM_NONE];ALL_TAC] THEN
  MATCH_MP_TAC ht_proves_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC `\p:term. F` ht_from_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `\p:term. F` ht_from_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[]]);;
