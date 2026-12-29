(* The ordinary rule may compute an intermediate named term with a
   fresh binder chosen by Model. Only the matched representative enters
   the database. All published terms live in the current signature. *)
needs "../proof/opaque.ml";;

let ht_arguments = new_recursive_definition ht_rule_RECURSION
 `(ht_arguments (HRefl t) = [t]) /\
  (ht_arguments (HAssume t) = [t]) /\
  (ht_arguments (HBeta t) = [t]) /\
  (ht_arguments (HTrans i j) = []) /\
  (ht_arguments (HComb i j) = []) /\
  (ht_arguments (HAbs t i) = [t]) /\
  (ht_arguments (HEqmp i j) = []) /\
  (ht_arguments (HDeduct i j) = []) /\
  (ht_arguments (HInst i sub) = APPEND (MAP FST sub) (MAP SND sub)) /\
  (ht_arguments (HType i tys) = [])`;;

let ht_legal = new_definition
 `ht_legal env r <=> ht_named_permitted r /\ ALL (ht_in_scope env) (ht_arguments r)`;;

let ht_proves_RULES,ht_proves_INDUCT,ht_proves_CASES = new_inductive_definition
 `(!env name rhs k q.
     ht_history env /\ ht_origin env name = SOME rhs /\
     ht_matches ([],ht_defeq name rhs) (k,q) /\ ALL (ht_in_scope env) (CONS q k)
     ==> ht_proves env k q) /\
  (!env db r h p k q.
     ht_history env /\ ht_legal env r /\
     (!i a b. ht_get db i a b ==> ht_proves env a b) /\
     ht_step r db h p /\ ht_matches (h,p) (k,q) /\ ALL (ht_in_scope env) (CONS q k)
     ==> ht_proves env k q)`;;

let HT_PROVES_FORMED = prove
 (`!env h p. ht_proves env h p ==>
     ht_history env /\ ALL (ht_in_scope env) (CONS p h) /\
     ALL (\t. t has_type Bool) (CONS p h) /\ ht_unique_hyps h`,
  MATCH_MP_TAC ht_proves_INDUCT THEN REWRITE_TAC[ht_matches;HT_HAS_TYPE] THEN
  MESON_TAC[]);;

let HT_SCOPE_LIST = prove
 (`!env name rhs ts. ht_fresh env name /\ ALL (ht_in_scope env) ts ==>
     ALL (ht_in_scope (CONS (name,rhs) env)) ts`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[HT_SCOPE_WEAKEN]);;

let HT_LEGAL_WEAKEN = prove
 (`!env name rhs r. ht_fresh env name /\ ht_legal env r ==>
    ht_legal (CONS (name,rhs) env) r`,
  REWRITE_TAC[ht_legal] THEN MESON_TAC[HT_SCOPE_LIST]);;

let ht_proves_weaken_spec =
 `!env h p. ht_proves env h p ==> !name rhs. ht_intro env name rhs ==>
    ht_proves (CONS (name,rhs) env) h p`;;

let HT_PROVES_WEAKEN = prove
 (ht_proves_weaken_spec,
  MATCH_MP_TAC ht_proves_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    ASSUME_TAC h THEN ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_intro] h))) THENL
   [MATCH_MP_TAC (CONJUNCT1 ht_proves_RULES) THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN
    ASM_SIMP_TAC[ht_history;HT_OLD_ORIGIN;HT_SCOPE_LIST];
    MATCH_MP_TAC (CONJUNCT2 ht_proves_RULES) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_SIMP_TAC[ht_history;HT_LEGAL_WEAKEN;HT_SCOPE_LIST] THEN ASM_MESON_TAC[]]);;
