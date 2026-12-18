(* Direct declarations use an explicit type for a constant and
   an explicit representation type for a subset. Neither the signature
   nor the declaration equations use stamped types. *)
needs "../proof/plain_derivation.ml";;

let ht_plain_entry_INDUCT,ht_plain_entry_RECURSION = define_type
 "ht_plain_entry = HPDefine string ht_plain_type ht_plain_tm
                 | HPSubset string num string string (string list) ht_plain_type ht_plain_tm";;

let ht_translate = new_recursive_definition ht_entry_RECURSION
 `(ht_translate (HDefine n t) = HPDefine n (ht_decode_type (typeof t)) (ht_decode_tm t)) /\
  (ht_translate (HSubset n k a r vs p) =
     HPSubset n k a r vs (ht_decode_type (domain (typeof p))) (ht_decode_tm p))`;;

let ht_poperators = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_poperators (HPDefine n b t) = []:(string#num#num)list) /\
  (ht_poperators (HPSubset n k a r vs b p) = [(n,k,LENGTH vs)])`;;

let ht_pschemes = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_pschemes (HPDefine n b t) = [(n,b)]) /\
  (ht_pschemes (HPSubset n k a r vs b p) =
     [(a,HFunT b (HAppT k (MAP HVarT vs))); (r,HFunT (HAppT k (MAP HVarT vs)) b)])`;;

let ht_pops = new_recursive_definition list_RECURSION
 `(ht_pops [] = [("ind",0,0)]) /\
  (ht_pops (CONS d es) = APPEND (ht_poperators d) (ht_pops es))`;;

let ht_psyms = new_recursive_definition list_RECURSION
 `(ht_psyms [] = []:(string#ht_plain_type)list) /\
  (ht_psyms (CONS d es) = APPEND (ht_pschemes d) (ht_psyms es))`;;

let ht_parity = new_definition
 `ht_parity es k n <=> MEM (k,n) (MAP SND (ht_pops es))`;;

let ht_psymbol = new_definition
 `ht_psymbol es n b <=> MEM (n,b) (ht_psyms es)`;;

let HT_TRANSLATE_OPS = prove
 (`!ds. ht_pops (MAP ht_translate ds) = ht_operators ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;ht_pops;ht_operators] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  ASM_REWRITE_TAC[ht_translate;ht_tyops;ht_poperators]);;

let HT_ENCODE_APP_VARS = prove
 (`!k vs. ht_encode_type (HAppT k (MAP HVarT vs)) = ht_tyapp k (MAP Tyvar vs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_encode_type;HT_ENCODE_TYPES] THEN
  AP_TERM_TAC THEN SPEC_TAC(`vs:string list`,`vs:string list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ht_encode_type]);;

let HT_TRANSLATE_SCHEMES = prove
 (`!ds d. ht_can_declare ds d ==>
    MAP (\p. FST p,ht_encode_type (SND p)) (ht_pschemes (ht_translate d)) = ht_schemes d`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_can_declare;ht_translate;ht_pschemes;ht_schemes;MAP;FST;SND;
    CONJUNCT1(CONJUNCT2(CONJUNCT2 ht_encode_type));HT_ENCODE_APP_VARS;CONS_11;PAIR_EQ;type_INJ] THEN
  MESON_TAC[HT_DECODE_OK;HT_LANGUAGE_TYPE]);;

let HT_TRANSLATE_SYMS = prove
 (`!ds. ht_signature ds ==>
     MAP (\p. FST p,ht_encode_type (SND p)) (ht_psyms (MAP ht_translate ds)) = ht_symbols ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MAP;ht_psyms;ht_symbols;MAP_APPEND] THEN
  ASM_SIMP_TAC[HT_TRANSLATE_SCHEMES] THEN MESON_TAC[HT_TRANSLATE_SCHEMES]);;

let HT_TRANSLATE_SIGNATURE = prove
 (`!ds. ht_signature ds ==>
    ht_parity (MAP ht_translate ds) = ht_arity ds /\
    ht_psymbol (MAP ht_translate ds) = ht_plain_symbol ds`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o GSYM o MATCH_MP HT_TRANSLATE_SYMS) THEN
  REWRITE_TAC[FUN_EQ_THM;ht_parity;ht_arity;HT_TRANSLATE_OPS;ht_psymbol;ht_plain_symbol] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MEM_MAP;EXISTS_PAIR_THM;FST;SND;PAIR_EQ;HT_ENCODE_INJ] THEN MESON_TAC[]);;

let ht_pbijections = new_definition
 `ht_pbijections k a r vs b p =
    let aty = HAppT k (MAP HVarT vs) in
    let absfn = HVFree (ht_const a) (HFunT b aty) in
    let repfn = HVFree (ht_const r) (HFunT aty b) in
    let x = HVFree (ht_user "a") aty in
    let y = HVFree (ht_user "r") b in
    (ht_plain_eq aty (HVApp absfn (HVApp repfn x)) x,
     ht_plain_eq HBoolT (HVApp (ht_plain_view p) y)
        (ht_plain_eq b (HVApp repfn (HVApp absfn y)) y))`;;

let ht_pfacts = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_pfacts (HPDefine n b t) =
       [ht_plain_eq b (HVFree (ht_const n) b) (ht_plain_view t)]) /\
  (ht_pfacts (HPSubset n k a r vs b p) =
       [FST (ht_pbijections k a r vs b p); SND (ht_pbijections k a r vs b p)])`;;

let ht_authorized = new_definition
 `ht_authorized axioms es v <=>
    (?p. axioms p /\ ht_plain_good (ht_parity es) (ht_psymbol es) p HBoolT /\ v = ht_plain_view p) \/
    (?d. MEM d es /\ MEM v (ht_pfacts d))`;;

let HT_TRANSLATE_DEFINE = prove
 (`!ds n t. ht_can_declare ds (HDefine n t) ==>
    MAP ht_view_code (ht_pfacts (ht_translate (HDefine n t))) =
    MAP (\p. ht_localize p []) (ht_entry_facts (HDefine n t))`,
  REWRITE_TAC[ht_can_declare] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`t:term`] HT_LIFT_ORIGIN) THEN
  ASM_REWRITE_TAC[ht_to_view] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_translate;ht_pfacts;ht_entry_facts;ht_defeq;MAP;HT_IMAGE_EQ;
    HT_VIEW_CODE_EQ;ht_view_code;ht_localize;ht_find_ref;typeof]);;

let HT_TRANSLATE_SUBSET = prove
 (`!ds n k a r vs p. ht_can_declare ds (HSubset n k a r vs p) ==>
    MAP ht_view_code (ht_pfacts (ht_translate (HSubset n k a r vs p))) =
    MAP (\t. ht_localize t []) (ht_entry_facts (HSubset n k a r vs p))`,
  REWRITE_TAC[ht_can_declare] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`p:term`] HT_TO_VIEW) THEN
  MP_TAC (SPECL [`ht_arity ds`;`domain (typeof p)`] HT_DECODE_OK) THEN
  SUBGOAL_THEN `codomain (typeof p) = Bool` ASSUME_TAC THENL
   [ASM_MESON_TAC[codomain]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_to_view] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ht_translate;ht_pfacts;ht_entry_facts;ht_pbijections;ht_bijections;
               LET_DEF;LET_END_DEF;FST;SND;MAP] THEN
  ASM_REWRITE_TAC[HT_IMAGE_EQ;HT_VIEW_CODE_EQ;ht_view_code;ht_localize;ht_find_ref;typeof;codomain;
    HT_ENCODE_APP_VARS;CONJUNCT1 ht_encode_type;CONJUNCT1(CONJUNCT2(CONJUNCT2 ht_encode_type))]);;

let HT_TRANSLATE_FACTS = prove
 (`!ds. ht_signature ds ==> !d p. MEM d ds /\ MEM p (ht_entry_facts d) ==>
     ?v. ht_localize p [] = ht_view_code v /\ MEM v (ht_pfacts (ht_translate d))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MEM] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT2 th) THEN DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC (CONJUNCT1 th)) THENL
   [SUBGOAL_THEN `MAP ht_view_code (ht_pfacts (ht_translate h)) =
        MAP (\t. ht_localize t []) (ht_entry_facts h)` ASSUME_TAC THENL
     [UNDISCH_TAC `ht_can_declare t h` THEN STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
      MESON_TAC[HT_TRANSLATE_DEFINE;HT_TRANSLATE_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `MEM (ht_localize p []) (MAP ht_view_code (ht_pfacts (ht_translate h)))` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[]; REWRITE_TAC[MEM_MAP] THEN MESON_TAC[]];
    ASM_MESON_TAC[]]);;

let HT_TRANSLATE_GRANTS = prove
 (`!policy ds. ht_signature ds ==>
     ht_grants policy ds (ht_authorized (IMAGE ht_decode_tm policy) (MAP ht_translate ds))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_grants;ht_authorized] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `ht_decode_tm p` THEN
    ASM_SIMP_TAC[HT_TRANSLATE_SIGNATURE;ht_to_view] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [GSYM IN] THEN REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[IN];
      MP_TAC(SPECL [`ds:ht_entry list`;`p:term`] HT_LIFT_TERM) THEN ASM_REWRITE_TAC[HT_PLAIN_BOOL]];
    SUBGOAL_THEN `?v. ht_localize p [] = ht_view_code v /\ MEM v (ht_pfacts (ht_translate d))`
      (X_CHOOSE_THEN `v:ht_view_tm` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[HT_TRANSLATE_FACTS]; ALL_TAC] THEN
    EXISTS_TAC `v:ht_view_tm` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    EXISTS_TAC `ht_translate d` THEN ASM_REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[]]);;

let ht_pderives = new_definition
 `ht_pderives axioms es =
    ht_plain_derives (ht_parity es) (ht_psymbol es) (ht_authorized axioms es)`;;

let HT_XPROOF_PLAIN = prove
 (`!policy ds h p. ht_xproof policy ds h p ==>
    ht_pderives (IMAGE ht_decode_tm policy) (MAP ht_translate ds)
      (IMAGE ht_to_view (set_of_list h)) (ht_to_view p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_signature ds` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_XPROOF_FORMED];ALL_TAC] THEN
  ASM_SIMP_TAC[ht_pderives;HT_TRANSLATE_SIGNATURE] THEN
  MATCH_MP_TAC HT_XPROOF_DIRECT THEN EXISTS_TAC `policy:term->bool` THEN
  ASM_SIMP_TAC[HT_TRANSLATE_GRANTS]);;
