(* Retaining an entry fixes its entire defining data. In particular a
   subset entry pins the predicate, not just its name and arity. *)
needs "../proof/type_context.ml";;

let ht_retains = new_definition
 `ht_retains ds es <=> !d:ht_entry. MEM d es ==> MEM d ds`;;

let HT_RETAINS_STEP = prove
 (`!ds d. ht_retains (CONS d ds) ds`,
  REWRITE_TAC[ht_retains;MEM] THEN MESON_TAC[]);;

let HT_SYMBOLS_MEMBER = prove
 (`!ds p. MEM p (ht_symbols ds) <=>
     ?d. MEM d ds /\ MEM p (ht_schemes d)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_symbols;MEM_APPEND;MEM] THEN MESON_TAC[]);;

let HT_OPERATORS_MEMBER = prove
 (`!ds p. MEM p (ht_operators ds) <=>
     p = ("ind",0,0) \/ ?d. MEM d ds /\ MEM p (ht_tyops d)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_operators;MEM_APPEND;MEM] THEN MESON_TAC[]);;

let HT_ARITY_MEMBER = prove
 (`!ds k n. ht_arity ds k n <=> ?s. MEM (s,k,n) (ht_operators ds)`,
  REWRITE_TAC[ht_arity;MEM_MAP;EXISTS_PAIR_THM;SND;PAIR_EQ] THEN MESON_TAC[]);;

let HT_RETAIN_TYPE = prove
 (`!ds es. ht_retains ds es ==>
   !ty. ht_type_ok (ht_arity es) ty ==> ht_type_ok (ht_arity ds) ty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_TYPE_OK_MONO THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_retains]) THEN
  REWRITE_TAC[HT_ARITY_MEMBER;HT_OPERATORS_MEMBER] THEN ASM_MESON_TAC[]);;

let HT_RETAIN_SYMBOL = prove
 (`!ds es c ty. ht_retains ds es /\ ht_symbol_instance es c ty
     ==> ht_symbol_instance ds c ty`,
  REWRITE_TAC[ht_retains;ht_symbol_instance;GSYM EX_MEM;HT_SYMBOLS_MEMBER] THEN
  MESON_TAC[]);;

let HT_RETAIN_LANGUAGE = prove
 (`!ds es. ht_retains ds es ==>
   !p. ht_in_language es p ==> ht_in_language ds p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_language] THEN
  ASM_MESON_TAC[HT_RETAIN_TYPE;HT_RETAIN_SYMBOL]);;

let HT_RETAIN_TERMS = prove
 (`!ds es ps. ht_retains ds es /\ ALL (ht_in_language es) ps
       ==> ALL (ht_in_language ds) ps`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[HT_RETAIN_LANGUAGE]);;

let HT_SCHEME_FRESH = prove
 (`!ds d name ty. ht_can_declare ds d /\ MEM (name,ty) (ht_schemes d) ==>
                   ~(?t. MEM (name,t) (ht_symbols ds))`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_can_declare;ht_symbol_fresh;ht_schemes;MEM;PAIR_EQ;
              MEM_MAP;EXISTS_PAIR_THM;FST] THEN MESON_TAC[]);;

let HT_OPERATOR_FRESH = prove
 (`!ds d name k n. ht_can_declare ds d /\ MEM (name,k,n) (ht_tyops d) ==>
      ~(?s j m. MEM (s,j,m) (ht_operators ds) /\ (name = s \/ k = j))`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_can_declare;ht_operator_fresh;ht_tyops;MEM;PAIR_EQ;
              MEM_MAP;EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;

let HT_SYMBOL_OWNER = prove
 (`!ds. ht_signature ds ==> !d e c a b.
     MEM d ds /\ MEM e ds /\
     MEM (c,a) (ht_schemes d) /\ MEM (c,b) (ht_schemes e)
     ==> d = e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[HT_SCHEME_FRESH;HT_SYMBOLS_MEMBER]);;

let HT_TYPE_OWNER = prove
 (`!ds. ht_signature ds ==> !d e c k n s j m.
     MEM d ds /\ MEM e ds /\
     MEM (c,k,n) (ht_tyops d) /\ MEM (s,j,m) (ht_tyops e) /\ (c = s \/ k = j)
     ==> d = e`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[HT_OPERATOR_FRESH;HT_OPERATORS_MEMBER]);;

let HT_RETAIN_IDENTITY = prove
 (`!ds es. ht_signature ds /\ ht_retains ds es ==>
    (!d e c a b. MEM d es /\ MEM e ds /\
       MEM (c,a) (ht_schemes d) /\ MEM (c,b) (ht_schemes e) ==> d = e) /\
    (!d e c k n s j m. MEM d es /\ MEM e ds /\
       MEM (c,k,n) (ht_tyops d) /\ MEM (s,j,m) (ht_tyops e) /\ (c = s \/ k = j)
       ==> d = e)`,
  REWRITE_TAC[ht_retains] THEN MESON_TAC[HT_SYMBOL_OWNER;HT_TYPE_OWNER]);;
