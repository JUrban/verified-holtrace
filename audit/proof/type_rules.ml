(* Inferences relative to the declarations in scope. A separate recursive
   judgment below discharges each subset's witness at the earlier signature.
   S and T are the same capture-avoiding operations as in the pure theory. *)
needs "../proof/type_slice.ml";;
needs "../proof/opaque_rules.ml";;

let ht_bijections = new_definition
 `ht_bijections k a r vs p =
    let aty = ht_tyapp k (MAP Tyvar vs) in
    let rty = domain (typeof p) in
    let absfn = Var (ht_const a) (Fun rty aty) in
    let repfn = Var (ht_const r) (Fun aty rty) in
    let x = Var (ht_user "a") aty in
    let y = Var (ht_user "r") rty in
    (Comb absfn (Comb repfn x) === x,
     Comb p y === (Comb repfn (Comb absfn y) === y))`;;

let ht_entry_facts = new_recursive_definition ht_entry_RECURSION
 `(ht_entry_facts (HDefine name rhs) = [ht_defeq name rhs]) /\
  (ht_entry_facts (HSubset name k a r vs p) =
     [FST (ht_bijections k a r vs p); SND (ht_bijections k a r vs p)])`;;

let ht_legal_types = new_definition
 `ht_legal_types ds r <=>
    !i tys. r = HType i tys ==>
       ALL (\p. ht_type_ok (ht_arity ds) (FST p)) tys`;;

let ht_admissible = new_definition
 `ht_admissible ds r <=>
    ht_named_permitted r /\ ALL (ht_in_language ds) (ht_arguments r) /\ ht_legal_types ds r`;;

let ht_xproof_RULES,ht_xproof_INDUCT,ht_xproof_CASES = new_inductive_definition
 `(!ds p. ht_signature ds /\ policy p /\ ht_in_language ds p /\
          ht_wt p /\ typeof p = Bool ==> ht_xproof policy ds [] p) /\
  (!ds d p k q.
     ht_signature ds /\ MEM d ds /\ MEM p (ht_entry_facts d) /\
     ht_matches ([],p) (k,q) /\ ALL (ht_in_language ds) (CONS q k)
     ==> ht_xproof policy ds k q) /\
  (!ds db r h p k q.
     ht_signature ds /\ ht_admissible ds r /\
     (!i a b. ht_get db i a b ==> ht_xproof policy ds a b) /\
     ht_step r db h p /\ ht_matches (h,p) (k,q) /\ ALL (ht_in_language ds) (CONS q k)
     ==> ht_xproof policy ds k q)`;;

let HT_XPROOF_FORMED = prove
 (`!policy ds h p. ht_xproof policy ds h p ==>
     ht_signature ds /\ ALL (ht_in_language ds) (CONS p h) /\
     ALL (\t. t has_type Bool) (CONS p h) /\ ht_unique_hyps h`,
  GEN_TAC THEN MATCH_MP_TAC ht_xproof_INDUCT THEN
  REWRITE_TAC[ht_matches;HT_HAS_TYPE;ALL] THEN MESON_TAC[ht_unique_hyps]);;

let HT_RETAIN_RULE = prove
 (`!ds es r. ht_retains ds es /\ ht_admissible es r ==> ht_admissible ds r`,
  REWRITE_TAC[ht_admissible;ht_legal_types;GSYM ALL_MEM] THEN
  MESON_TAC[HT_RETAIN_LANGUAGE;HT_RETAIN_TYPE]);;

let HT_XPROOF_WEAKEN = prove
 (`!policy es h p. ht_xproof policy es h p ==> !ds.
     ht_signature ds /\ ht_retains ds es ==> ht_xproof policy ds h p`,
  GEN_TAC THEN MATCH_MP_TAC ht_xproof_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (el 0 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_RETAIN_LANGUAGE];
    MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`d:ht_entry`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_RETAIN_TERMS;ht_retains];
    MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_RETAIN_TERMS;HT_RETAIN_RULE]]);;

let ht_inhabited = new_recursive_definition ht_entry_RECURSION
 `(ht_inhabited policy ds (HDefine name rhs) <=> T) /\
  (ht_inhabited policy ds (HSubset name k a r vs p) <=>
     ?w. ht_in_language ds w /\ ht_wt w /\ typeof w = domain (typeof p) /\
         ht_xproof policy ds [] (Comb p w))`;;

let ht_theory = new_recursive_definition list_RECURSION
 `(ht_theory policy [] <=> T) /\
  (ht_theory policy (CONS d ds) <=>
      ht_theory policy ds /\ ht_can_declare ds d /\ ht_inhabited policy ds d)`;;

let HT_THEORY_SIGNATURE = prove
 (`!policy ds. ht_theory policy ds ==> ht_signature ds`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ht_theory;ht_signature]);;

let HT_THEORY_STEP = prove
 (`!policy ds d h p. ht_theory policy (CONS d ds) /\ ht_xproof policy ds h p
      ==> ht_xproof policy (CONS d ds) h p`,
  MESON_TAC[HT_XPROOF_WEAKEN;HT_THEORY_SIGNATURE;HT_RETAINS_STEP]);;

let HT_THEORY_BEFORE = prove
 (`!policy d ds. ht_theory policy ds /\ MEM d ds ==>
     ?after before. ds = APPEND after (CONS d before) /\ ht_theory policy before /\
                    ht_can_declare before d /\ ht_inhabited policy before d`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;ht_theory] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`[]:ht_entry list`;`t:ht_entry list`] THEN ASM_REWRITE_TAC[APPEND];
    FIRST_X_ASSUM (fun th -> MP_TAC (MATCH_MP th
        (CONJ (ASSUME `ht_theory policy t`) (ASSUME `MEM (d:ht_entry) t`)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `after:ht_entry list`
      (X_CHOOSE_THEN `before:ht_entry list` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:ht_entry) after`;`before:ht_entry list`] THEN
    ASM_REWRITE_TAC[APPEND]]);;

let HT_SUBSET_BEFORE = prove
 (`!policy ds name k a r vs p.
    ht_theory policy ds /\ MEM (HSubset name k a r vs p) ds ==>
    ?after before w.
      ds = APPEND after (CONS (HSubset name k a r vs p) before) /\
      ht_theory policy before /\ ht_can_declare before (HSubset name k a r vs p) /\
      ht_in_language before w /\ ht_wt w /\ typeof w = domain (typeof p) /\
      ht_xproof policy before [] (Comb p w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_THEORY_BEFORE) THEN
  REWRITE_TAC[ht_inhabited] THEN MESON_TAC[]);;
