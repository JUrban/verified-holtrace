(* The inference rules compare terms up to alpha and hypotheses as
   sets. Operations on these views do not depend on a choice of fresh
   names, including when type instantiation identifies two variables. *)
needs "../proof/plain_language.ml";;
needs "../proof/projected.ml";;

let ht_view_tm_INDUCT,ht_view_tm_RECURSION = define_type
 "ht_view_tm = HVFree string ht_plain_type | HVBound num
             | HVEq ht_plain_type | HVSel ht_plain_type
             | HVApp ht_view_tm ht_view_tm | HVAbs ht_plain_type ht_view_tm";;

let ht_view_code = new_recursive_definition ht_view_tm_RECURSION
 `(!s ty. ht_view_code (HVFree s ty) = HLeaf (HFree (Var s (ht_encode_type ty)))) /\
  (!i. ht_view_code (HVBound i) = HLeaf (HBound i)) /\
  (!ty. ht_view_code (HVEq ty) = HEq (ht_encode_type ty)) /\
  (!ty. ht_view_code (HVSel ty) = HSel (ht_encode_type ty)) /\
  (!f x. ht_view_code (HVApp f x) = HApp (ht_view_code f) (ht_view_code x)) /\
  (!ty b. ht_view_code (HVAbs ty b) = HLam (ht_encode_type ty) (ht_view_code b))`;;

let HT_VIEW_CODE_INJ = prove
 (`!t u. ht_view_code t = ht_view_code u <=> t = u`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (DISCH_TAC THEN GEN_TAC) THEN
  STRUCT_CASES_TAC (SPEC `u:ht_view_tm` (cases "ht_view_tm")) THEN
  ASM_REWRITE_TAC[ht_view_code;ht_local_INJ;ht_local_DISTINCT;ht_local_ref_INJ;ht_local_ref_DISTINCT;
    term_INJ;HT_ENCODE_INJ;injectivity "ht_view_tm";distinctness "ht_view_tm"]);;

let ht_view_close = new_recursive_definition ht_view_tm_RECURSION
 `(ht_view_close x a k (HVFree s ty) =
      if s = x /\ ty = a then HVBound k else HVFree s ty) /\
  (ht_view_close x a k (HVBound i) = HVBound i) /\
  (ht_view_close x a k (HVEq ty) = HVEq ty) /\
  (ht_view_close x a k (HVSel ty) = HVSel ty) /\
  (ht_view_close x a k (HVApp f t) = HVApp (ht_view_close x a k f) (ht_view_close x a k t)) /\
  (ht_view_close x a k (HVAbs ty b) = HVAbs ty (ht_view_close x a (SUC k) b))`;;

let HT_VIEW_CODE_CLOSE = prove
 (`!t x a k. ht_view_code (ht_view_close x a k t) =
       ht_close (Var x (ht_encode_type a)) k (ht_view_code t)`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_code;ht_view_close;ht_close;ht_close_ref;term_INJ;HT_ENCODE_INJ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[ht_view_code]);;

let ht_plain_view = new_recursive_definition ht_plain_tm_RECURSION
 `(ht_plain_view (HVarM s ty) = HVFree s ty) /\
  (ht_plain_view (HEqM ty) = HVEq ty) /\
  (ht_plain_view (HSelM ty) = HVSel ty) /\
  (ht_plain_view (HAppM f t) = HVApp (ht_plain_view f) (ht_plain_view t)) /\
  (ht_plain_view (HAbsM x ty b) = HVAbs ty (ht_view_close x ty 0 (ht_plain_view b)))`;;

let HT_PLAIN_VIEW = prove
 (`!t. ht_view_code (ht_plain_view t) = ht_localize (ht_encode_tm t) []`,
  MATCH_MP_TAC ht_plain_tm_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_plain_view;ht_view_code;ht_encode_tm;HT_VIEW_CODE_CLOSE;HT_LOCAL_BIND] THEN
  REWRITE_TAC[ht_localize;ht_find_ref]);;

let HT_PLAIN_ALPHA = prove
 (`!t u. ACONV (ht_encode_tm t) (ht_encode_tm u) <=> ht_plain_view t = ht_plain_view u`,
  REWRITE_TAC[GSYM HT_LOCAL_ACONV;GSYM HT_PLAIN_VIEW;HT_VIEW_CODE_INJ]);;

let ht_view_free = new_recursive_definition ht_view_tm_RECURSION
 `(ht_view_free x a (HVFree s ty) <=> s = x /\ ty = a) /\
  (ht_view_free x a (HVBound i) <=> F) /\
  (ht_view_free x a (HVEq ty) <=> F) /\
  (ht_view_free x a (HVSel ty) <=> F) /\
  (ht_view_free x a (HVApp f t) <=> ht_view_free x a f \/ ht_view_free x a t) /\
  (ht_view_free x a (HVAbs ty b) <=> ht_view_free x a b)`;;

let HT_VIEW_CODE_FREE = prove
 (`!t x a. ht_occurs (ht_view_code t) (Var x (ht_encode_type a)) <=> ht_view_free x a t`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_code;ht_view_free;ht_occurs;ht_local_ref_INJ;ht_local_ref_DISTINCT;
              term_INJ;HT_ENCODE_INJ] THEN MESON_TAC[]);;

let ht_view_inst = new_recursive_definition ht_view_tm_RECURSION
 `(ht_view_inst sub (HVFree s ty) = HVFree s (ht_plain_subst sub ty)) /\
  (ht_view_inst sub (HVBound i) = HVBound i) /\
  (ht_view_inst sub (HVEq ty) = HVEq (ht_plain_subst sub ty)) /\
  (ht_view_inst sub (HVSel ty) = HVSel (ht_plain_subst sub ty)) /\
  (ht_view_inst sub (HVApp f t) = HVApp (ht_view_inst sub f) (ht_view_inst sub t)) /\
  (ht_view_inst sub (HVAbs ty b) = HVAbs (ht_plain_subst sub ty) (ht_view_inst sub b))`;;

let HT_VIEW_CODE_INST = prove
 (`!t sub. ht_view_code (ht_view_inst sub t) = ht_linst (ht_encode_sub sub) (ht_view_code t)`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_code;ht_view_inst;ht_linst;ht_inst_ref;ht_vinst;HT_ENCODE_SUBSTITUTION] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_encode_vsub = new_definition
 `ht_encode_vsub sub = MAP (\p. ht_encode_tm (FST p),ht_encode_tm (SND p)) sub`;;

let HT_ENCODE_REV = prove
 (`!sub t d. ht_encode_tm (REV_ASSOCD t sub d) =
            REV_ASSOCD (ht_encode_tm t) (ht_encode_vsub sub) (ht_encode_tm d)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_encode_vsub;MAP;REV_ASSOCD;
      FST;SND;HT_ENCODE_TM_INJ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let ht_view_subst = new_recursive_definition ht_view_tm_RECURSION
 `(ht_view_subst sub (HVFree s ty) =
      ht_plain_view (REV_ASSOCD (HVarM s ty) sub (HVarM s ty))) /\
  (ht_view_subst sub (HVBound i) = HVBound i) /\
  (ht_view_subst sub (HVEq ty) = HVEq ty) /\
  (ht_view_subst sub (HVSel ty) = HVSel ty) /\
  (ht_view_subst sub (HVApp f t) = HVApp (ht_view_subst sub f) (ht_view_subst sub t)) /\
  (ht_view_subst sub (HVAbs ty b) = HVAbs ty (ht_view_subst sub b))`;;

let HT_VIEW_CODE_SUBST = prove
 (`!t sub. ht_view_code (ht_view_subst sub t) =
       ht_lreplace (ht_limage (ht_encode_vsub sub)) (ht_view_code t)`,
  MATCH_MP_TAC ht_view_tm_INDUCT THEN
  REWRITE_TAC[ht_view_code;ht_view_subst;ht_lreplace;ht_lreplace_ref;ht_limage;
              HT_PLAIN_VIEW;HT_ENCODE_REV;ht_encode_tm] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_PLAIN_SUBSTITUTIONS = prove
 (`(!t sub. ht_localize (VSUBST (ht_encode_vsub sub) (ht_encode_tm t)) [] =
            ht_view_code (ht_view_subst sub (ht_plain_view t))) /\
   (!t sub. ht_localize (INST (ht_encode_sub sub) (ht_encode_tm t)) [] =
            ht_view_code (ht_view_inst sub (ht_plain_view t)))`,
  REWRITE_TAC[HT_LOCAL_VSUBST;HT_LOCAL_INST;HT_VIEW_CODE_SUBST;HT_VIEW_CODE_INST;HT_PLAIN_VIEW]);;
