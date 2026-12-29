(* Relabel operator numbers in the direct calculus. A permutation fixes
   ind and acts uniformly on types, terms, rules and theory updates.
   This lets the conclusion use the original goals file's numbering. *)
needs "../../proof/operator_move.ml";;

let ht_op_type = new_recursive_definition ht_plain_type_RECURSION
 `(ht_op_type f HBoolT = HBoolT) /\
  (!x. ht_op_type f (HVarT x) = HVarT x) /\
  (!a b. ht_op_type f (HFunT a b) = HFunT (ht_op_type f a) (ht_op_type f b)) /\
  (!k xs. ht_op_type f (HAppT k xs) = HAppT (f k) (ht_op_types f xs)) /\
  (ht_op_types f [] = []) /\
  (!x xs. ht_op_types f (CONS x xs) = CONS (ht_op_type f x) (ht_op_types f xs))`;;

let ht_op_term = new_recursive_definition ht_plain_tm_RECURSION
 `(ht_op_term f (HVarM n a) = HVarM n (ht_op_type f a)) /\
  (ht_op_term f (HEqM a) = HEqM (ht_op_type f a)) /\
  (ht_op_term f (HSelM a) = HSelM (ht_op_type f a)) /\
  (ht_op_term f (HAppM s t) = HAppM (ht_op_term f s) (ht_op_term f t)) /\
  (ht_op_term f (HAbsM n a t) = HAbsM n (ht_op_type f a) (ht_op_term f t))`;;

let ht_op_view = new_recursive_definition ht_view_tm_RECURSION
 `(ht_op_view f (HVFree n a) = HVFree n (ht_op_type f a)) /\
  (ht_op_view f (HVBound i) = HVBound i) /\
  (ht_op_view f (HVEq a) = HVEq (ht_op_type f a)) /\
  (ht_op_view f (HVSel a) = HVSel (ht_op_type f a)) /\
  (ht_op_view f (HVApp s t) = HVApp (ht_op_view f s) (ht_op_view f t)) /\
  (ht_op_view f (HVAbs a t) = HVAbs (ht_op_type f a) (ht_op_view f t))`;;

let ht_op_entry = new_recursive_definition ht_plain_entry_RECURSION
 `(ht_op_entry f (HPDefine n b t) = HPDefine n (ht_op_type f b) (ht_op_term f t)) /\
  (ht_op_entry f (HPSubset n k a r vs b p) =
     HPSubset n (f k) a r vs (ht_op_type f b) (ht_op_term f p))`;;

let ht_op_perm = new_definition
 `ht_op_perm f <=> f 0 = 0 /\ (!i j. f i = f j <=> i = j) /\ (!j. ?i. f i = j)`;;

let HT_OP_TYPES = prove
 (`!f ts. ht_op_types f ts = MAP (ht_op_type f) ts`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_op_type;MAP]);;

let HT_OP_VARS = prove
 (`!f. (!t. ht_plain_vars (ht_op_type f t) = ht_plain_vars t) /\
       (!ts. ht_plain_varlist (ht_op_types f ts) = ht_plain_varlist ts)`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_op_type;ht_plain_vars] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OP_INVERSE = prove
 (`!f g. (!i. g(f i) = i) ==>
         (!t. ht_op_type g (ht_op_type f t) = t) /\
         (!ts. ht_op_types g (ht_op_types f ts) = ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_op_type] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OP_TYPE_INJ = prove
 (`!f. ht_op_perm f ==> !t u. ht_op_type f t = ht_op_type f u <=> t = u`,
  REWRITE_TAC[ht_op_perm] THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?g:num->num. !i. g(f i) = i` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\j:num. @i. (f:num->num) i = j` THEN ASM_REWRITE_TAC[SELECT_REFL];
    ASM_MESON_TAC[HT_OP_INVERSE]]);;

let HT_OP_TERM_INJ = prove
 (`!f. ht_op_perm f ==> !t u. ht_op_term f t = ht_op_term f u <=> t = u`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY (DISCH_TAC THEN GEN_TAC) THEN
  STRUCT_CASES_TAC (SPEC `u:ht_plain_tm` (cases "ht_plain_tm")) THEN
  ASM_SIMP_TAC[ht_op_term;HT_OP_TYPE_INJ;injectivity "ht_plain_tm";distinctness "ht_plain_tm"]);;

let HT_OP_VIEW_INJ = prove
 (`!f. ht_op_perm f ==> !t u. ht_op_view f t = ht_op_view f u <=> t = u`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY (DISCH_TAC THEN GEN_TAC) THEN
  STRUCT_CASES_TAC (SPEC `u:ht_view_tm` (cases "ht_view_tm")) THEN
  ASM_SIMP_TAC[ht_op_view;HT_OP_TYPE_INJ;injectivity "ht_view_tm";distinctness "ht_view_tm"]);;

let HT_OP_CLOSE = prove
 (`!f. ht_op_perm f ==> !t x a k.
    ht_op_view f (ht_view_close x a k t) =
    ht_view_close x (ht_op_type f a) k (ht_op_view f t)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_op_view;ht_view_close] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HT_OP_TYPE_INJ] THEN COND_CASES_TAC THEN REWRITE_TAC[ht_op_view]);;

let HT_OP_VIEW = prove
 (`!f. ht_op_perm f ==> !t.
     ht_op_view f (ht_plain_view t) = ht_plain_view (ht_op_term f t)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_op_view;ht_plain_view;ht_op_term;HT_OP_CLOSE]);;

let HT_OP_FREE = prove
 (`!f. ht_op_perm f ==> !t x a.
     ht_view_free x (ht_op_type f a) (ht_op_view f t) <=> ht_view_free x a t`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_view_free;ht_op_view;HT_OP_TYPE_INJ]);;

let ht_op_tsub = new_definition
 `ht_op_tsub f (sub:(ht_plain_type#string)list) = MAP (\p. ht_op_type f (FST p),SND p) sub`;;

let HT_OP_REV = prove
 (`!f sub (x:string) d. ht_op_type f (REV_ASSOCD x sub d) =
                REV_ASSOCD x (ht_op_tsub f sub) (ht_op_type f d)`,
  GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_op_tsub;MAP;REV_ASSOCD;FST;SND] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_op_tsub]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OP_SUBST = prove
 (`!f sub.
     (!t. ht_op_type f (ht_plain_subst sub t) =
          ht_plain_subst (ht_op_tsub f sub) (ht_op_type f t)) /\
     (!ts. ht_op_types f (ht_plain_substs sub ts) =
           ht_plain_substs (ht_op_tsub f sub) (ht_op_types f ts))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ht_plain_type_INDUCT THEN
  REWRITE_TAC[ht_op_type;ht_plain_subst;HT_OP_REV] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OP_INST = prove
 (`!f sub t. ht_op_view f (ht_view_inst sub t) =
       ht_view_inst (ht_op_tsub f sub) (ht_op_view f t)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_op_view;ht_view_inst;HT_OP_SUBST] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_op_sub = new_definition
 `ht_op_sub f sub = MAP (\p. ht_op_term f (FST p),ht_op_term f (SND p)) sub`;;

let HT_OP_LOOKUP = prove
 (`!f. ht_op_perm f ==> !sub x d. ht_op_term f (REV_ASSOCD x sub d) =
      REV_ASSOCD (ht_op_term f x) (ht_op_sub f sub) (ht_op_term f d)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_op_sub;MAP;REV_ASSOCD;FST;SND] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[HT_OP_TERM_INJ] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OP_REPLACE = prove
 (`!f. ht_op_perm f ==> !sub t. ht_op_view f (ht_view_subst sub t) =
          ht_view_subst (ht_op_sub f sub) (ht_op_view f t)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ht_op_view;ht_view_subst;HT_OP_VIEW;HT_OP_LOOKUP;ht_op_term]);;

let HT_OP_HAS_TYPE = prove
 (`!f t a. ht_plain_has_type t a ==>
    ht_plain_has_type (ht_op_term f t) (ht_op_type f a)`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_has_type_INDUCT THEN
  REWRITE_TAC[ht_op_term;ht_op_type] THEN REPEAT CONJ_TAC THEN MESON_TAC[ht_plain_has_type_RULES]);;

let HT_OP_OPS = prove
 (`!f. ht_op_perm f ==> !es.
    ht_pops (MAP (ht_op_entry f) es) =
    MAP (\p. FST p,f(FST(SND p)),SND(SND p)) (ht_pops es)`,
  GEN_TAC THEN REWRITE_TAC[ht_op_perm] THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP;ht_pops;MAP_APPEND;FST;SND] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_plain_entry` (cases "ht_plain_entry")) THEN
  REWRITE_TAC[ht_op_entry;ht_poperators;MAP;FST;SND]);;

let HT_OP_PARAMETERS = prove
 (`!f vs. ht_op_types f (MAP HVarT vs) = MAP HVarT vs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_op_type;MAP]);;

let HT_OP_SYMS = prove
 (`!f es. ht_psyms (MAP (ht_op_entry f) es) =
     MAP (\p. FST p,ht_op_type f (SND p)) (ht_psyms es)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ht_psyms;MAP_APPEND] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_plain_entry` (cases "ht_plain_entry")) THEN
  REWRITE_TAC[ht_op_entry;ht_pschemes;ht_op_type;HT_OP_PARAMETERS;MAP;FST;SND]);;

let HT_OP_ARITY = prove
 (`!f. ht_op_perm f ==>
    !es k n. ht_parity (MAP (ht_op_entry f) es) (f k) n <=> ht_parity es k n`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ht_parity;HT_OP_OPS] THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_op_perm]) THEN
  REWRITE_TAC[GSYM MAP_o] THEN ASM_REWRITE_TAC[o_DEF;MEM_MAP;EXISTS_PAIR_THM;FST;SND;PAIR_EQ]);;

let HT_OP_SYMBOL = prove
 (`!f es n a. ht_psymbol es n a ==>
      ht_psymbol (MAP (ht_op_entry f) es) n (ht_op_type f a)`,
  REWRITE_TAC[ht_psymbol;HT_OP_SYMS;MEM_MAP;EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN
  MESON_TAC[]);;

let HT_OP_OK = prove
 (`!f. ht_op_perm f ==> !es t.
      ht_plain_ok (ht_parity es) t ==>
      ht_plain_ok (ht_parity (MAP (ht_op_entry f) es)) (ht_op_type f t)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_plain_ok_INDUCT THEN
  REWRITE_TAC[ht_op_type;HT_OP_TYPES] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_plain_ok_RULES];REWRITE_TAC[ht_plain_ok_RULES];
    MESON_TAC[ht_plain_ok_RULES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (last (CONJUNCTS (SPEC_ALL ht_plain_ok_RULES))) THEN
    ASM_SIMP_TAC[LENGTH_MAP;HT_OP_ARITY;MEM_MAP] THEN ASM_MESON_TAC[]]);;

let HT_OP_INSTANCE = prove
 (`!f. ht_op_perm f ==> !es a b. ht_plain_instance (ht_parity es) a b ==>
     ht_plain_instance (ht_parity (MAP (ht_op_entry f) es)) (ht_op_type f a) (ht_op_type f b)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_plain_instance] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `ht_op_tsub f (sub:(ht_plain_type#string)list)` THEN ASM_REWRITE_TAC[GSYM (CONJUNCT1 (SPEC_ALL HT_OP_SUBST));HT_OP_VARS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`f:num->num`;`sub:(ht_plain_type#string)list`] HT_OP_SUBST) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[ht_op_type] o SPEC `HVarT x` o CONJUNCT1) THEN
  ASM_MESON_TAC[HT_OP_OK]);;

let HT_OP_LANGUAGE = prove
 (`!f. ht_op_perm f ==> !es t.
     ht_plain_language (ht_parity es) (ht_psymbol es) t ==>
     ht_plain_language (ht_parity (MAP (ht_op_entry f) es))
                       (ht_psymbol (MAP (ht_op_entry f) es)) (ht_op_term f t)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_op_term;ht_plain_language] THEN REPEAT CONJ_TAC THEN
  ASM_MESON_TAC[HT_OP_OK;HT_OP_INSTANCE;HT_OP_SYMBOL]);;

let HT_OP_GOOD = prove
 (`!f. ht_op_perm f ==> !es t a. ht_pgood es t a ==>
      ht_pgood (MAP (ht_op_entry f) es) (ht_op_term f t) (ht_op_type f a)`,
  REWRITE_TAC[ht_pgood;ht_plain_good] THEN MESON_TAC[HT_OP_LANGUAGE;HT_OP_HAS_TYPE]);;

let HT_OP_FACTS = prove
 (`!f. ht_op_perm f ==> !d.
    ht_pfacts (ht_op_entry f d) = MAP (ht_op_view f) (ht_pfacts d)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_entry_INDUCT THEN
  ASM_SIMP_TAC[ht_op_entry;ht_pfacts;ht_pbijections;LET_DEF;LET_END_DEF;MAP;FST;SND;
    ht_plain_eq;ht_op_view;ht_op_type;HT_OP_PARAMETERS;HT_OP_VIEW]);;

let HT_OP_AUTH = prove
 (`!f axioms. ht_op_perm f /\ (!p. axioms p ==> axioms (ht_op_term f p)) ==>
    !es v. ht_authorized axioms es v ==>
       ht_authorized axioms (MAP (ht_op_entry f) es) (ht_op_view f v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_authorized;GSYM ht_plain_good] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `ht_op_term f p` THEN
    ASM_SIMP_TAC[HT_OP_VIEW] THEN
    MP_TAC (REWRITE_RULE[ht_pgood;ht_op_type]
      (SPECL [`es:ht_plain_entry list`;`p:ht_plain_tm`;`HBoolT`]
        (MATCH_MP HT_OP_GOOD (ASSUME `ht_op_perm f`)))) THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN EXISTS_TAC `ht_op_entry f d` THEN ASM_SIMP_TAC[HT_OP_FACTS;MEM_MAP] THEN ASM_MESON_TAC[]]);;

let HT_OP_REPLACEMENTS = prove
 (`!f. ht_op_perm f ==> !es sub.
      ht_plain_replacements (ht_parity es) (ht_psymbol es) sub ==>
      ht_plain_replacements (ht_parity (MAP (ht_op_entry f) es))
                            (ht_psymbol (MAP (ht_op_entry f) es)) (ht_op_sub f sub)`,
  REWRITE_TAC[ht_plain_replacements;ht_op_sub;MEM_MAP;EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  MAP_EVERY EXISTS_TAC [`x:string`;`ht_op_type f a`] THEN
  ASM_SIMP_TAC[ht_op_term;REWRITE_RULE[ht_pgood] HT_OP_GOOD]);;

let HT_OP_DELETE = prove
 (`!f. ht_op_perm f ==> !h p.
    IMAGE (ht_op_view f) (h DELETE p) = (IMAGE (ht_op_view f) h) DELETE (ht_op_view f p)`,
  REWRITE_TAC[EXTENSION;IN_IMAGE;IN_DELETE] THEN MESON_TAC[HT_OP_VIEW_INJ]);;

let HT_OP_ABS = prove
 (`!f. ht_op_perm f ==> !x a t.
     ht_op_view f (ht_plain_abs x a t) =
       ht_plain_abs x (ht_op_type f a) (ht_op_view f t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_op_view;ht_plain_abs;HT_OP_CLOSE]);;

let HT_OP_EQ = prove
 (`!f a t u. ht_op_view f (ht_plain_eq a t u) =
    ht_plain_eq (ht_op_type f a) (ht_op_view f t) (ht_op_view f u)`,
  REWRITE_TAC[ht_plain_eq;ht_op_view]);;

let HT_OP_IMAGES = prove
 (`!f. ht_op_perm f ==>
    (!s h. IMAGE (ht_op_view f) (IMAGE (ht_view_subst s) h) =
            IMAGE (ht_view_subst (ht_op_sub f s)) (IMAGE (ht_op_view f) h)) /\
    (!s h. IMAGE (ht_op_view f) (IMAGE (ht_view_inst s) h) =
            IMAGE (ht_view_inst (ht_op_tsub f s)) (IMAGE (ht_op_view f) h))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  ASM_SIMP_TAC[o_DEF;HT_OP_REPLACE;HT_OP_INST]);;

let HT_OP_DERIVES = prove
 (`!f axioms. ht_op_perm f /\ (!p. axioms p ==> axioms (ht_op_term f p)) ==>
    !es h t. ht_pderives axioms es h t ==>
    ht_pderives axioms (MAP (ht_op_entry f) es) (IMAGE (ht_op_view f) h) (ht_op_view f t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[ht_pderives] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_OP_AUTH) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1) THEN
  let perm = ASSUME `ht_op_perm f` in
  let good = REWRITE_RULE[ht_pgood] (MATCH_MP HT_OP_GOOD perm) in
  let boolean = REWRITE_RULE[ht_op_type]
    (SPECL [`es:ht_plain_entry list`;`t:ht_plain_tm`;`HBoolT`] good) in
  let ok = MATCH_MP HT_OP_OK perm in
  MATCH_MP_TAC ht_plain_derives_INDUCT THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES;IMAGE_UNION;HT_OP_DELETE;HT_OP_IMAGES;
    HT_OP_EQ;HT_OP_ABS;ht_op_view;ht_op_type;HT_OP_VIEW;HT_OP_REPLACE;HT_OP_INST] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (ht_plain_rule 0) THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (ht_plain_rule 1) THEN ASM_SIMP_TAC[good];
    MATCH_MP_TAC (ht_plain_rule 2) THEN ASM_SIMP_TAC[GEN_ALL boolean];
    MATCH_MP_TAC (ht_plain_rule 3) THEN ASM_SIMP_TAC[good;ok];
    MATCH_MP_TAC (ht_plain_rule 4) THEN EXISTS_TAC `ht_op_view f m` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (ht_plain_rule 5) THEN EXISTS_TAC `ht_op_type f a` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (ht_plain_rule 6) THEN ASM_SIMP_TAC[ok;IN_IMAGE] THEN ASM_MESON_TAC[HT_OP_FREE];
    MATCH_MP_TAC (ht_plain_rule 7) THEN EXISTS_TAC `ht_op_view f l` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (ht_plain_rule 8) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (ht_plain_rule 9) THEN ASM_SIMP_TAC[HT_OP_REPLACEMENTS];
    MATCH_MP_TAC (ht_plain_rule 10) THEN
    ASM_REWRITE_TAC[ht_op_tsub;ALL_MAP;o_DEF;FST] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN
    ASM_SIMP_TAC[GSYM ALL_MEM;ok]]);;

let HT_OP_FRESH = prove
 (`!f. ht_op_perm f ==>
   (!es n. ht_psym_fresh (MAP (ht_op_entry f) es) n <=> ht_psym_fresh es n) /\
   (!es n k. ht_pop_fresh (MAP (ht_op_entry f) es) n (f k) <=> ht_pop_fresh es n k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_psym_fresh;ht_pop_fresh;HT_OP_SYMS;HT_OP_OPS] THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_op_perm]) THEN
  REWRITE_TAC[GSYM MAP_o] THEN ASM_REWRITE_TAC[o_DEF;MEM_MAP;FST;SND]);;

let HT_OP_TMVARS = prove
 (`!f t. ht_ptmvars (ht_op_term f t) = ht_ptmvars t`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_op_term;ht_ptmvars;HT_OP_VARS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_OP_ONTO = prove
 (`!f. ht_op_perm f ==> !t. ?a. ht_op_type f a = t`,
  GEN_TAC THEN REWRITE_TAC[ht_op_perm] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (X_CHOOSE_TAC `g:num->num` o REWRITE_RULE[SKOLEM_THM] o
    check (is_exists o snd o dest_forall o concl)) THEN
  GEN_TAC THEN EXISTS_TAC `ht_op_type g t` THEN ASM_MESON_TAC[HT_OP_INVERSE]);;

let HT_OP_CLOSED = prove
 (`!f. ht_op_perm f ==> !t. ht_pclosed t ==> ht_pclosed (ht_op_term f t)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_pclosed] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `b:ht_plain_type` (SUBST1_TAC o SYM) o SPEC `a:ht_plain_type` o
    MATCH_MP HT_OP_ONTO) THEN
  ASM_SIMP_TAC[GSYM HT_OP_VIEW;HT_OP_FREE]);;

let HT_OP_UPDATE = prove
 (`!f axioms. ht_op_perm f /\ (!p. axioms p ==> axioms (ht_op_term f p)) ==>
    !es d. ht_pupdate axioms es d ==>
           ht_pupdate axioms (MAP (ht_op_entry f) es) (ht_op_entry f d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_OP_DERIVES) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC ht_plain_entry_INDUCT THEN
  ASM_SIMP_TAC[ht_op_entry;ht_pupdate;HT_OP_FRESH;HT_OP_TMVARS;HT_OP_VARS] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_OP_GOOD;HT_OP_CLOSED;HT_OP_OK] THEN
  CONJ_TAC THENL
   [MP_TAC (REWRITE_RULE[ht_op_type]
      (SPECL [`es:ht_plain_entry list`;`a6:ht_plain_tm`;`HFunT a5 HBoolT`]
        (MATCH_MP HT_OP_GOOD (ASSUME `ht_op_perm f`)))) THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ht_op_term f w` THEN ASM_SIMP_TAC[HT_OP_GOOD] THEN
    FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun u -> MP_TAC (MATCH_MP th u))) THEN
    ASM_SIMP_TAC[IMAGE_CLAUSES;HT_OP_VIEW;ht_op_term]]);;

let HT_OP_THEORY = prove
 (`!f axioms. ht_op_perm f /\ (!p. axioms p ==> axioms (ht_op_term f p)) ==>
    !es. ht_ptheory axioms es ==> ht_ptheory axioms (MAP (ht_op_entry f) es)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_ptheory;MAP] THEN ASM_MESON_TAC[HT_OP_UPDATE]);;
