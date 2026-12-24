(* The direct calculus checks constant occurrences against a
   signature of direct type schemes. *)
needs "../proof/term_translation.ml";;
needs "../proof/type_slice.ml";;

let HT_APP_SCHEME = prove
 (`!ds n k a r vs p. ht_type_ok (ht_arity (CONS (HSubset n k a r vs p) ds))
     (ht_tyapp k (MAP Tyvar vs))`,
  REWRITE_TAC[HT_TYPE_OK_APP;LENGTH_MAP;ht_arity;ht_operators;ht_tyops;APPEND;MAP;SND;MEM;MEM_MAP] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `(n:string,k:num,LENGTH(vs:string list))` THEN REWRITE_TAC[SND];
    MESON_TAC[ht_type_ok_RULES]]);;

let HT_DECLARED_SCHEMES = prove
 (`!ds d. ht_can_declare ds d ==>
    !n ty. MEM (n,ty) (ht_schemes d) ==> ht_type_ok (ht_arity (CONS d ds)) ty`,
  GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_can_declare;ht_schemes;MEM;PAIR_EQ] THEN CONJ_TAC THENL
   [MESON_TAC[HT_RETAIN_TYPE;HT_RETAINS_STEP;HT_LANGUAGE_TYPE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (GEN_ALL(el 2 (CONJUNCTS (SPEC_ALL ht_type_ok_RULES)))) THEN
  REWRITE_TAC[HT_APP_SCHEME] THEN
  ASM_MESON_TAC[HT_RETAIN_TYPE;HT_RETAINS_STEP]);;

let HT_SIGNATURE_SCHEMES = prove
 (`!ds. ht_signature ds ==> !n ty. MEM (n,ty) (ht_symbols ds) ==> ht_type_ok (ht_arity ds) ty`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;ht_symbols;MEM;MEM_APPEND] THEN
  ASM_MESON_TAC[HT_DECLARED_SCHEMES;HT_RETAIN_TYPE;HT_RETAINS_STEP]);;

let ht_plain_symbol = new_definition
 `ht_plain_symbol ds n ty <=> MEM (n,ht_encode_type ty) (ht_symbols ds)`;;

let HT_PLAIN_SYMBOL = prove
 (`!ds n ty. ht_signature ds /\ ht_plain_ok (ht_arity ds) ty ==>
    (ht_symbol_instance ds n (ht_encode_type ty) <=>
     ?pat. ht_plain_symbol ds n pat /\ ht_plain_instance (ht_arity ds) pat ty)`,
  REWRITE_TAC[ht_symbol_instance;GSYM EX_MEM;EXISTS_PAIR_THM;FST;SND;ht_plain_symbol] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:string` (X_CHOOSE_THEN `p:type` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ht_type_ok (ht_arity ds) p` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_SIGNATURE_SCHEMES];ALL_TAC] THEN
    FIRST_ASSUM (X_CHOOSE_THEN `pat:ht_plain_type` STRIP_ASSUME_TAC o MATCH_MP HT_ENCODE_RANGE) THEN
    EXISTS_TAC `pat:ht_plain_type` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_PLAIN_INSTANCE];
    DISCH_THEN(X_CHOOSE_THEN `pat:ht_plain_type` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`n:string`;`ht_encode_type pat`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_PLAIN_INSTANCE;HT_ENCODE_OK;HT_SIGNATURE_SCHEMES]]);;

let ht_plain_language = new_recursive_definition ht_plain_tm_RECURSION
 `(ht_plain_language sigty schemes (HVarM n ty) <=>
     ht_plain_ok sigty ty /\
     ((?x. n = ht_user x) \/
      (?c pat. n = ht_const c /\ schemes c pat /\ ht_plain_instance sigty pat ty))) /\
  (ht_plain_language sigty schemes (HEqM ty) <=> ht_plain_ok sigty ty) /\
  (ht_plain_language sigty schemes (HSelM ty) <=> ht_plain_ok sigty ty) /\
  (ht_plain_language sigty schemes (HAppM f x) <=>
     ht_plain_language sigty schemes f /\ ht_plain_language sigty schemes x) /\
  (ht_plain_language sigty schemes (HAbsM n ty b) <=>
     ht_plain_ok sigty ty /\ (?x. n = ht_user x) /\ ht_plain_language sigty schemes b)`;;

let HT_ENCODE_LANGUAGE = prove
 (`!ds. ht_signature ds ==> !t.
    (ht_in_language ds (ht_encode_tm t) <=>
     ht_plain_language (ht_arity ds) (ht_plain_symbol ds) t)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_plain_language;ht_encode_tm;ht_in_language;HT_ENCODE_OK] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY (STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ASM_MESON_TAC[HT_PLAIN_SYMBOL]);;

let HT_DECODE_LANGUAGE = prove
 (`!ds t. ht_signature ds /\ ht_in_language ds t ==>
    ht_plain_language (ht_arity ds) (ht_plain_symbol ds) (ht_decode_tm t)`,
  MESON_TAC[HT_ENCODE_LANGUAGE;HT_ENCODE_TM]);;

let HT_PLAIN_JUDGMENT = prove
 (`!ds t. ht_signature ds /\ ht_in_language ds t /\ ht_wt t ==>
    ?!u. ht_encode_tm u = t /\
         ht_plain_language (ht_arity ds) (ht_plain_symbol ds) u /\
         ht_plain_has_type u (ht_decode_type (typeof t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `ht_decode_tm t` THEN ASM_SIMP_TAC[HT_DECODE_LANGUAGE;GSYM HT_ENCODE_TYPING] THEN
    MP_TAC(SPECL [`ds:ht_entry list`;`t:term`] HT_LANGUAGE_TYPE) THEN
    MP_TAC(SPECL [`ds:ht_entry list`;`t:term`] HT_ENCODE_TM) THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DECODE_OK) THEN
    ASM_REWRITE_TAC[GSYM HT_HAS_TYPE];
    MESON_TAC[HT_ENCODE_TM_INJ]]);;
