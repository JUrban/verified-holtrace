(* A change of binder spelling leaves the names of declarations, type
   parameters and free variables alone. In particular every new binder
   must still be a user variable, never a constant. *)
needs "../../proof/scale_gate.ml";;

let ht_user_binders = new_recursive_definition term_RECURSION
 `(ht_user_binders (Var s ty) <=> T) /\
  (ht_user_binders (Equal ty) <=> T) /\
  (ht_user_binders (Select ty) <=> T) /\
  (ht_user_binders (Comb f x) <=> ht_user_binders f /\ ht_user_binders x) /\
  (ht_user_binders (Abs n ty t) <=> (?x. n = ht_user x) /\ ht_user_binders t)`;;

let HT_LANGUAGE_BINDERS = prove
 (`!ds t. ht_in_language ds t ==> ht_user_binders t`,
  GEN_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_language;ht_user_binders] THEN MESON_TAC[]);;

let ht_binder_env = new_definition
 `ht_binder_env ds env <=>
    ALL (\p. typeof(FST p) = typeof(SND p) /\ ht_in_language ds (SND p)) env`;;

let HT_BINDER_PAIR = prove
 (`!ds env t u. ht_binder_env ds env /\ ALPHAVARS env (t,u) /\ ht_in_language ds t
               ==> typeof t = typeof u /\ ht_in_language ds u`,
  GEN_TAC THEN REWRITE_TAC[ht_binder_env] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALPHAVARS;ALL;FST;SND] THENL [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC (ISPEC `h:term#term` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[PAIR_EQ;FST;SND] THEN ASM_MESON_TAC[]);;

let HT_BINDER_TERM = prove
 (`!ds t u env. ht_binder_env ds env /\ RACONV env (t,u) /\
     ht_in_language ds t /\ ht_wt t /\ ht_user_binders u ==>
     ht_in_language ds u /\ ht_wt u /\ typeof t = typeof u /\ ht_tmvars t = ht_tmvars u`,
  GEN_TAC THEN MATCH_MP_TAC term_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (DISCH_TAC THEN GEN_TAC) THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `u:term` (cases "term")) THEN
  REWRITE_TAC[RACONV;ht_user_binders;ht_wt;typeof;ht_tmvars] THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
      FIRST_ASSUM (fun j -> MP_TAC (MATCH_MP HT_BINDER_PAIR (CONJ h (CONJ i j)))))) THEN
    REWRITE_TAC[typeof] THEN MESON_TAC[];
    MESON_TAC[];MESON_TAC[];
    REWRITE_TAC[ht_in_language] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (CONJUNCTS_THEN2
      (MP_TAC o SPECL [`a0':term`;`env:(term#term)list`])
      (MP_TAC o SPECL [`a1':term`;`env:(term#term)list`])) THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[ht_in_language] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`a2':term`;`CONS (Var a0 a1,Var a0' a1') env`]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_binder_env]) THEN
    ASM_REWRITE_TAC[ht_binder_env;ALL;FST;SND;typeof;ht_in_language] THEN ASM_MESON_TAC[]]);;

let HT_BINDER_BODY = prove
 (`!ds t u. ACONV t u /\ ht_user_binders u /\
     ht_in_language ds t /\ ht_wt t /\ ht_closed_rhs t ==>
     ht_in_language ds u /\ ht_wt u /\ typeof t = typeof u /\
     ht_tmvars t = ht_tmvars u /\ ht_closed_rhs u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ACONV] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`t:term`;`u:term`;`[]:(term#term)list`] HT_BINDER_TERM) THEN
  ASM_REWRITE_TAC[ht_binder_env;ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[GSYM ACONV;GSYM HT_LOCAL_ACONV] o
    check (fun h -> fst(strip_comb(concl h)) = `RACONV`)) THEN
  FIRST_X_ASSUM (MP_TAC o check (fun h -> fst(strip_comb(concl h)) = `ht_closed_rhs`)) THEN
  REWRITE_TAC[ht_closed_rhs;GSYM (REWRITE_RULE[MEM]
    (SPECL [`t:term`;`[]:term list`] HT_LOCAL_FREE));GSYM (REWRITE_RULE[MEM]
    (SPECL [`u:term`;`[]:term list`] HT_LOCAL_FREE))] THEN MESON_TAC[]);;

let ht_body = new_recursive_definition ht_entry_RECURSION
 `(ht_body (HDefine n t) = t) /\
  (ht_body (HSubset n k a r vs t) = t)`;;

let ht_set_body = new_recursive_definition ht_entry_RECURSION
 `(ht_set_body (HDefine n t) u = HDefine n u) /\
  (ht_set_body (HSubset n k a r vs t) u = HSubset n k a r vs u)`;;

let HT_SET_BODY = prove
 (`!d. ht_set_body d (ht_body d) = d /\
       (!t. ht_body (ht_set_body d t) = t /\
            (!u. ht_set_body (ht_set_body d t) u = ht_set_body d u))`,
  MATCH_MP_TAC ht_entry_INDUCT THEN REWRITE_TAC[ht_body;ht_set_body]);;

let ht_binder_match = new_definition
 `ht_binder_match d e <=>
    ht_set_body d (ht_body e) = e /\ ht_localize (ht_body d) [] = ht_localize (ht_body e) []`;;

let HT_BINDER_MATCH = prove
 (`(!d. ht_binder_match d d) /\ (!d e. ht_binder_match d e ==> ht_binder_match e d) /\
   (!d e f. ht_binder_match d e /\ ht_binder_match e f ==> ht_binder_match d f)`,
  REWRITE_TAC[ht_binder_match] THEN MESON_TAC[HT_SET_BODY]);;

let HT_BINDER_DECLARE = prove
 (`!ds d e. ht_can_declare ds d /\ ht_binder_match d e /\ ht_user_binders (ht_body e)
             ==> ht_can_declare ds e /\ ht_schemes e = ht_schemes d /\
                 ht_tyops e = ht_tyops d /\ typeof (ht_body e) = typeof (ht_body d)`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_binder_match;HT_LOCAL_ACONV;ht_body;ht_can_declare] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> MP_TAC (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
     (SPEC `ds:ht_entry list` HT_BINDER_BODY)) h)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun h -> is_eq(concl h) && rhs(concl h) = `e:ht_entry`)) THEN
  REWRITE_TAC[ht_set_body;ht_can_declare;ht_schemes;ht_tyops;ht_body;ht_parameters] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_parameters]) THEN EVERY_ASSUM (fun h -> if is_eq(concl h) && free_in `e:ht_entry` (rhs(concl h))
    then SUBST1_TAC (SYM h) else ALL_TAC) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_BINDER_DOMAINS = prove
 (`!d e. ht_binder_match d e ==>
    ht_tyops e = ht_tyops d /\ MAP FST (ht_schemes e) = MAP FST (ht_schemes d)`,
  MATCH_MP_TAC ht_entry_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_binder_match] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  REWRITE_TAC[ht_set_body;ht_schemes;ht_tyops;MAP;FST]);;

let ht_rebinding = new_definition
 `ht_rebinding ds f <=>
    !d. MEM d ds ==> ht_binder_match d (f d) /\ ht_user_binders (ht_body (f d))`;;

let HT_BINDER_CONTEXT = prove
 (`!ds es. ht_operators ds = ht_operators es /\ ht_symbols ds = ht_symbols es ==>
    ht_in_language ds = ht_in_language es /\ ht_can_declare ds = ht_can_declare es /\
    ht_admissible ds = ht_admissible es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_arity ds = ht_arity es` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM;ht_arity];ALL_TAC] THEN
  SUBGOAL_THEN `ht_in_language ds = ht_in_language es` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC term_INDUCT THEN
    ASM_REWRITE_TAC[ht_in_language;ht_symbol_instance;ht_arity] THEN MESON_TAC[];
    ASM_REWRITE_TAC[FUN_EQ_THM;ht_admissible;ht_legal_types;ht_arity] THEN
    MATCH_MP_TAC ht_entry_INDUCT THEN
    ASM_REWRITE_TAC[ht_can_declare;ht_symbol_fresh;ht_operator_fresh;ht_arity]]);;

let HT_REBIND_CONS = prove
 (`!d ds f. ht_rebinding (CONS d ds) f <=>
        ht_binder_match d (f d) /\ ht_user_binders (ht_body(f d)) /\ ht_rebinding ds f`,
  REWRITE_TAC[ht_rebinding;MEM] THEN MESON_TAC[]);;

let HT_BINDER_SIGNATURE = prove
 (`!f ds. ht_signature ds /\ ht_rebinding ds f ==>
    ht_signature (MAP f ds) /\
    ht_operators (MAP f ds) = ht_operators ds /\ ht_symbols (MAP f ds) = ht_symbols ds /\
    (!d. MEM d ds ==> typeof (ht_body (f d)) = typeof (ht_body d))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MAP;MEM] THEN
  REWRITE_TAC[HT_REBIND_CONS;ht_operators;ht_symbols] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> STRIP_ASSUME_TAC (MATCH_MP th
    (CONJ (ASSUME `ht_signature t`) (ASSUME `ht_rebinding t f`)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_CONTEXT (CONJ h i)))) THEN
  MP_TAC (SPECL [`t:ht_entry list`;`h:ht_entry`;`(f:ht_entry->ht_entry) h`] HT_BINDER_DECLARE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_BINDER_FACTS = prove
 (`!d e. ht_binder_match d e /\ typeof (ht_body e) = typeof (ht_body d)
    ==> MAP (\t. ht_localize t []) (ht_entry_facts e) =
        MAP (\t. ht_localize t []) (ht_entry_facts d)`,
  MATCH_MP_TAC ht_entry_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_binder_match;ht_body] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun h -> is_eq(concl h) && rhs(concl h) = `e:ht_entry`)) THEN
  REWRITE_TAC[ht_set_body;ht_entry_facts;ht_defeq;ht_bijections;LET_DEF;LET_END_DEF;
              FST;SND;equation;typeof;MAP;ht_localize] THEN ASM_REWRITE_TAC[]);;

let HT_BINDER_FACT = prove
 (`!d e p. ht_binder_match d e /\ typeof (ht_body e) = typeof (ht_body d) /\
           MEM p (ht_entry_facts d) ==> ?q. MEM q (ht_entry_facts e) /\ ACONV q p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (ht_localize p []) (MAP (\t. ht_localize t []) (ht_entry_facts e))` MP_TAC THENL
   [MP_TAC (SPECL [`d:ht_entry`;`e:ht_entry`] HT_BINDER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[];
    REWRITE_TAC[MEM_MAP;GSYM HT_LOCAL_ACONV] THEN MESON_TAC[]]);;

let HT_REBIND_PROOF = prove
 (`!policy ds h p. ht_xproof policy ds h p ==>
     !f. ht_rebinding ds f ==> ht_xproof policy (MAP f ds) h p`,
  GEN_TAC THEN MATCH_MP_TAC ht_xproof_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_SIGNATURE (CONJ h i)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_CONTEXT (CONJ h i)))) THENL
   [MATCH_MP_TAC (el 0 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    ASM_REWRITE_TAC[];
    MP_TAC (SPECL [`d:ht_entry`;`(f:ht_entry->ht_entry) d`;`p:term`] HT_BINDER_FACT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ht_rebinding];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:term` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`(f:ht_entry->ht_entry) d`;`r:term`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_matches;GSYM HT_LOCAL_ACONV]) THEN
    ASM_REWRITE_TAC[ht_matches;GSYM HT_LOCAL_ACONV];
    MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`db:(term list#term)list`;`r:ht_rule`;`h:term list`;`p:term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let HT_REBIND_EMPTY = prove
 (`!t. VSUBST [] t = t`,
  MATCH_MP_TAC term_INDUCT THEN
  ASM_SIMP_TAC[VSUBST;REV_ASSOCD;FILTER;EX;LET_DEF;LET_END_DEF]);;

let HT_REBIND_ALPHA = prove
 (`!policy ds p q. ht_xproof policy ds [] p /\ ACONV p q /\
                   ht_in_language ds q /\ ht_wt q /\ typeof q = Bool
      ==> ht_xproof policy ds [] q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_XPROOF_FORMED) THEN
  MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC `policy:term->bool` ht_xproof_RULES))) THEN
  MAP_EVERY EXISTS_TAC [`[([]:term list,p:term)]`;`HInst 0 []`;`[]:term list`;`p:term`] THEN
  ASM_REWRITE_TAC[ht_admissible;ht_named_permitted;ht_arguments;ht_legal_types;
    distinctness "ht_rule";ht_step;ht_get;ht_matches;ALL;ht_unique_hyps;MAP;MEM;
    LENGTH;EL;HD;ARITH;HT_REBIND_EMPTY;PAIR_EQ;APPEND;ARITH_RULE `i < 1 <=> i = 0`] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o check(is_pair o rhs o concl)) THEN ASM_REWRITE_TAC[EL;HD;PAIR_EQ] THEN ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`[]:term list`;`p:term`] THEN REWRITE_TAC[MAP]]);;

let HT_REBIND_WITNESS = prove
 (`!policy ds f d e. ht_signature ds /\ ht_rebinding ds f /\
     ht_can_declare ds d /\ ht_can_declare ds e /\ ht_binder_match d e /\
     typeof (ht_body e) = typeof (ht_body d) /\ ht_inhabited policy ds d
     ==> ht_inhabited policy (MAP f ds) e`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_binder_match;ht_body] THEN
  STRIP_TAC THEN UNDISCH_TAC `ht_can_declare ds e` THEN FIRST_X_ASSUM (fun th ->
    let t = SYM(REWRITE_RULE[ht_set_body] th) in
    if lhs(concl t) = `e:ht_entry` then
      SUBST1_TAC t
    else failwith "entry") THEN
  REWRITE_TAC[ht_inhabited;ht_can_declare] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_can_declare;ht_inhabited;ht_body]) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_SIGNATURE (CONJ h i)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_CONTEXT (CONJ h i)))) THEN
  FIRST_X_ASSUM (X_CHOOSE_THEN `w:term` STRIP_ASSUME_TAC o check(is_exists o concl)) THEN
  EXISTS_TAC `w:term` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_REBIND_ALPHA THEN EXISTS_TAC `Comb a5 w` THEN
  ASM_SIMP_TAC[HT_REBIND_PROOF;ht_in_language;ht_wt;typeof;
    GSYM HT_LOCAL_ACONV;ht_localize] THEN
  ASM_MESON_TAC[codomain;HT_REBIND_PROOF]);;

let HT_REBIND_THEORY = prove
 (`!policy f ds. ht_theory policy ds /\ ht_rebinding ds f ==>
       ht_theory policy (MAP f ds)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_theory;MAP;HT_REBIND_CONS] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_THEORY_SIGNATURE) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_SIGNATURE (CONJ h i)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC (MATCH_MP HT_BINDER_CONTEXT (CONJ h i)))) THEN
  MP_TAC (SPECL [`t:ht_entry list`;`h:ht_entry`;`(f:ht_entry->ht_entry) h`] HT_BINDER_DECLARE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];MATCH_MP_TAC HT_REBIND_WITNESS THEN EXISTS_TAC `h:ht_entry` THEN
    ASM_REWRITE_TAC[]]);;
