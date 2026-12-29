(* The direct theory checks each update in the earlier signature.
   Its witness premise refers to that signature and those facts alone. *)
needs "../proof/plain_context.ml";;

let ht_ptmvars = new_recursive_definition ht_plain_tm_RECURSION
 `(ht_ptmvars (HVarM n a) = ht_plain_vars a) /\
  (ht_ptmvars (HEqM a) = ht_plain_vars a) /\
  (ht_ptmvars (HSelM a) = ht_plain_vars a) /\
  (ht_ptmvars (HAppM f x) = APPEND (ht_ptmvars f) (ht_ptmvars x)) /\
  (ht_ptmvars (HAbsM n a b) = APPEND (ht_plain_vars a) (ht_ptmvars b))`;;

let ht_pclosed = new_definition
 `ht_pclosed t <=> !x a. ~ht_view_free (ht_user x) a (ht_plain_view t)`;;

let ht_psym_fresh = new_definition
 `ht_psym_fresh es name <=>
    ~(name = "") /\ ~(name = "=") /\ ~(name = "@") /\ ~MEM name (MAP FST (ht_psyms es))`;;

let ht_pop_fresh = new_definition
 `ht_pop_fresh es name k <=>
    ~(name = "") /\ ~(name = "bool") /\ ~(name = "fun") /\
    ~MEM name (MAP FST (ht_pops es)) /\
    ~MEM k (MAP (\d. FST (SND d)) (ht_pops es))`;;

let ht_pgood = new_definition
 `ht_pgood es = ht_plain_good (ht_parity es) (ht_psymbol es)`;;

let ht_pupdate = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_pupdate axioms es (HPDefine n b t) <=>
     ht_psym_fresh es n /\ ht_pgood es t b /\ ht_pclosed t /\
     ALL (\x. MEM x (ht_plain_vars b)) (ht_ptmvars t)) /\
  (ht_pupdate axioms es (HPSubset n k a r vs b p) <=>
     ht_pop_fresh es n k /\ ht_psym_fresh es a /\ ht_psym_fresh es r /\ ~(a = r) /\
     ht_ordered_names vs /\ ALL (\v. MEM v vs) (ht_ptmvars p) /\ ALL (\v. MEM v (ht_ptmvars p)) vs /\
     ht_plain_ok (ht_parity es) b /\ ht_pgood es p (HFunT b HBoolT) /\ ht_pclosed p /\
     ?w. ht_pgood es w b /\ ht_pderives axioms es {} (ht_plain_view (HAppM p w)))`;;

let ht_ptheory = new_recursive_definition list_RECURSION
 `(ht_ptheory axioms [] <=> T) /\
  (ht_ptheory axioms (CONS d es) <=> ht_ptheory axioms es /\ ht_pupdate axioms es d)`;;

let HT_TRANSLATE_FRESH = prove
 (`!ds. ht_signature ds ==>
     ht_psym_fresh (MAP ht_translate ds) = ht_symbol_fresh ds /\
     ht_pop_fresh (MAP ht_translate ds) = ht_operator_fresh ds`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o GSYM o MATCH_MP HT_TRANSLATE_SYMS) THEN
  REWRITE_TAC[FUN_EQ_THM;ht_psym_fresh;ht_symbol_fresh;ht_pop_fresh;ht_operator_fresh;HT_TRANSLATE_OPS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MEM_MAP;EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN MESON_TAC[]);;

let HT_PLAIN_TMVARS = prove
 (`!t. ht_tmvars (ht_encode_tm t) = ht_ptmvars t`,
  MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_encode_tm;ht_tmvars;ht_ptmvars;HT_ENCODE_VARIABLES] THEN MESON_TAC[]);;

let HT_PLAIN_CLOSED = prove
 (`!t. ht_closed_rhs (ht_encode_tm t) ==> ht_pclosed t`,
  REWRITE_TAC[ht_closed_rhs;ht_pclosed;GSYM HT_VIEW_CODE_FREE;HT_PLAIN_VIEW;HT_LOCAL_FREE;MEM] THEN
  MESON_TAC[]);;

let HT_TRANSLATE_BODY = prove
 (`!ds t. ht_signature ds /\ ht_in_language ds t /\ ht_wt t /\ ht_closed_rhs t ==>
    ht_pgood (MAP ht_translate ds) (ht_decode_tm t) (ht_decode_type (typeof t)) /\
    ht_pclosed (ht_decode_tm t) /\
    ht_ptmvars (ht_decode_tm t) = ht_tmvars t /\
    ht_plain_vars (ht_decode_type (typeof t)) = ht_tyvars (typeof t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`ds:ht_entry list`;`t:term`] HT_LIFT_ORIGIN) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ht_pgood;HT_TRANSLATE_SIGNATURE;HT_LIFT_TERM;
    GSYM HT_PLAIN_TMVARS;GSYM (CONJUNCT1 HT_ENCODE_VARIABLES);
    SPEC `ds:ht_entry list` HT_ENCODE_TM;HT_PLAIN_CLOSED]);;

let HT_TRANSLATE_PREDICATE = prove
 (`!sigty ty. ty = Fun (domain ty) Bool /\ ht_type_ok sigty (domain ty) ==>
    ht_decode_type ty = HFunT (ht_decode_type (domain ty)) HBoolT`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`sigty:num->num->bool`;`domain ty`;`Bool`] HT_PLAIN_ARROW) THEN
  ASM_REWRITE_TAC[ht_type_ok_RULES;HT_PLAIN_BOOL] THEN ASM_MESON_TAC[]);;

let HT_TRANSLATE_UPDATE = prove
 (`!policy ds d. ht_signature ds /\ ht_can_declare ds d /\ ht_inhabited policy ds d ==>
    ht_pupdate (IMAGE ht_decode_tm policy) (MAP ht_translate ds) (ht_translate d)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_entry_INDUCT THEN
  REWRITE_TAC[ht_can_declare;ht_inhabited;ht_translate;ht_pupdate;ht_parameters] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC (SPECL [`ds:ht_entry list`;`a1:term`] HT_TRANSLATE_BODY) THEN
    ASM_SIMP_TAC[HT_TRANSLATE_FRESH] THEN MESON_TAC[];
    MP_TAC (SPECL [`ds:ht_entry list`;`a5:term`] HT_TRANSLATE_BODY) THEN
    MP_TAC (SPECL [`ht_arity ds`;`typeof a5`] HT_TRANSLATE_PREDICATE) THEN
    MP_TAC (SPECL [`ht_arity ds`;`domain (typeof a5)`] HT_DECODE_OK) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[HT_TRANSLATE_FRESH;HT_TRANSLATE_SIGNATURE] THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    EXISTS_TAC `ht_decode_tm w` THEN CONJ_TAC THENL
     [MP_TAC (SPECL [`ds:ht_entry list`;`w:term`] HT_LIFT_TERM) THEN
      ASM_SIMP_TAC[ht_pgood;HT_TRANSLATE_SIGNATURE];
      FIRST_ASSUM (MP_TAC o MATCH_MP HT_XPROOF_PLAIN) THEN
      REWRITE_TAC[ht_to_view;ht_decode_tm;set_of_list;IMAGE_CLAUSES]]]);;

let HT_TRANSLATE_THEORY = prove
 (`!policy ds. ht_theory policy ds ==>
     ht_ptheory (IMAGE ht_decode_tm policy) (MAP ht_translate ds)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_theory;ht_ptheory;MAP] THEN
  ASM_MESON_TAC[HT_TRANSLATE_UPDATE;HT_THEORY_SIGNATURE]);;
