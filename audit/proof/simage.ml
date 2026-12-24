(* First-match lookup for simultaneous INST. A free leaf which has
   no replacement keeps its original projected ID. This formulation
   is total even on projected subterms below a binder. *)
needs "../../proof/project_filter.ml";;

let ht_simage = new_recursive_definition list_RECURSION
 `(ht_simage [] v = HLeaf(HFree v)) /\
  (ht_simage (CONS (p:term#term) il) v =
     if SND p = v then ht_localize (FST p) [] else ht_simage il v)`;;

let ht_smask = new_recursive_definition list_RECURSION
 `(ht_smask h [] = word 0:int32) /\
  (ht_smask h (CONS (p:term#term) il) =
     word_or (ht_ref_mask h (HFree(SND p))) (ht_smask h il))`;;

let HT_SIMAGE_VAR = prove
 (`!il x ty. ht_simage il (Var x ty) = ht_limage il (Var x ty)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_simage;ht_limage;REV_ASSOCD;ht_localize;ht_find_ref] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[]);;

let HT_REPLACE_CONG = prove
 (`!t f g. (!v. ht_occurs t v ==> f v = g v) ==>
      ht_lreplace f t = ht_lreplace g t`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_lreplace;ht_occurs;ht_local_INJ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ht_local_ref_INDUCT THEN REWRITE_TAC[ht_lreplace_ref] THEN MESON_TAC[];
    MESON_TAC[]]);;

let HT_SIMAGE = prove
 (`!t il. ht_lreplace (ht_simage il) (ht_localize t []) =
           ht_localize (VSUBST il t) []`,
  REWRITE_TAC[HT_LOCAL_VSUBST] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC HT_REPLACE_CONG THEN MESON_TAC[HT_LOCAL_VAR_ONLY;HT_SIMAGE_VAR]);;

let HT_SMASK_MISS = prove
 (`!il h v. ~bit (h v MOD 32) (ht_smask h il) ==>
       ht_simage il v = HLeaf (HFree v)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_smask;ht_simage;BIT_WORD_OR_ALT;DE_MORGAN_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:term#term`;`il:(term#term)list`] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `~bit (h v MOD 32) (ht_ref_mask h (HFree(SND(p:term#term))))` THEN
    ASM_REWRITE_TAC[ht_ref_mask;BIT_WORD_SHL;BIT_WORD_1;DIMINDEX_32] THEN ARITH_TAC;
    ASM_MESON_TAC[]]);;

let HT_SIMAGE_ID = prove
 (`!t. ht_lreplace (ht_simage []) t = t`,
  MATCH_MP_TAC ht_local_INDUCT THEN REWRITE_TAC[ht_lreplace;ht_local_INJ] THEN
  MATCH_MP_TAC ht_local_ref_INDUCT THEN REWRITE_TAC[ht_lreplace_ref;ht_simage]);;

let HT_REPLACE_SKIP = prove
 (`!t h il. word_and (ht_proj_mask h t) (ht_smask h il) = word 0 ==>
           ht_lreplace (ht_simage il) t = t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HT_SIMAGE_ID] THEN
  MATCH_MP_TAC HT_REPLACE_CONG THEN REWRITE_TAC[ht_simage] THEN
  X_GEN_TAC `v:term` THEN DISCH_TAC THEN MATCH_MP_TAC HT_SMASK_MISS THEN
  EXISTS_TAC `h:term->num` THEN
  FIRST_X_ASSUM (MP_TAC o AP_TERM `bit ((h:term->num) v MOD 32):int32->bool`) THEN
  REWRITE_TAC[BIT_WORD_0;BIT_WORD_AND_ALT;HT_PROJ_MASK_BIT;HT_MASK_BIT] THEN ASM_MESON_TAC[]);;
