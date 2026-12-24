(* The definition slot is the most recently consumed manifest row.
   The preceding rows count names, including both names of each subset
   type. Their count can exceed the number of constant equations. *)
needs "../../proof/typed_x.ml";;
needs "../outer-proof/opaque_theorem.ml";;

let HT_TD_KEY = prove
 (`!n. MAP val (ht_mf_key n) = ht_text n`,
  REWRITE_TAC[ht_mf_key;ht_text] THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[MAP;VAL_WORD;DIMINDEX_8;ARITH;MOD_LT;HT_ASCII_BOUND]);;

let HT_TD_LAST_PIN = prove
 (`!root pins name rhs ds pin rows.
    ht_td_manifest root pins (CONS (HDefine name rhs) ds) pin rows ==>
    ~(name = "") /\ LENGTH(ht_consumed ds) < LENGTH pins /\
    pin = ht_pin_at root (SUC(LENGTH(ht_consumed ds))) /\
    MAP val (SND(FST(EL (LENGTH(ht_consumed ds)) pins))) = ht_text name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_manifest;ht_td_names;ht_names_ready;
    ht_consumed;ht_schemes;MAP_APPEND;MAP;FST;GSYM APPEND_ASSOC;APPEND] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_MF_PREFIX) THEN
  UNDISCH_TAC `ht_mf_valid (ht_mf_key name)` THEN
  DISCH_THEN (fun h -> SUBGOAL_THEN `~(name:string = "")` ASSUME_TAC THENL
    [DISCH_TAC THEN MP_TAC h THEN ASM_REWRITE_TAC[ht_mf_valid;HT_MF_PRIMITIVES];ALL_TAC]) THEN
  FIRST_X_ASSUM (fun h -> LABEL_TAC "names" h THEN MP_TAC(AP_TERM `LENGTH:(byte list)list->num` h)) THEN
  REWRITE_TAC[LENGTH_MAP;LENGTH_APPEND;LENGTH;ARITH_RULE `n+SUC 0 = SUC n`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(ht_consumed ds) < LENGTH(pre:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)`
    ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "names" (MP_TAC o AP_TERM `EL (LENGTH(ht_consumed ds)):(byte list)list->byte list`) THEN
  ASM_SIMP_TAC[EL_MAP;LENGTH_MAP;EL_APPEND;LT_REFL;SUB_REFL;EL;HD;LENGTH_APPEND;ARITH_RULE `n < SUC n`] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[HT_TD_KEY] THEN ASM_ARITH_TAC);;

let HT_TD_DEF_RECORD = prove
 (`!ds name rhs tys tms db labels args policy i.
    ALL (ht_in_language (CONS (HDefine name rhs) ds)) tms /\ ALL ht_wt tms /\
    ht_decode_slot (LENGTH tms) args = SOME(i,[]) /\ ht_slot tms i (ht_defeq name rhs) ==>
    ht_full_record policy (CONS 116 args)
      (CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs)) =
    SOME(CONS (HDefine name rhs) ds,tys,tms,CONS ([],ht_defeq name rhs) db,labels,HIdle)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_BT_RECORD THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[ht_full_claim;ht_matches;ALL;ht_unique_hyps;ht_entry_facts;MEM;ACONV_REFL] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ht_slot tms i (ht_defeq name rhs)` THEN REWRITE_TAC[ht_slot] THEN
    UNDISCH_TAC `ALL ht_wt tms` THEN REWRITE_TAC[GSYM ALL_EL] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH(tms:term list) - 1 - i`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[ht_defeq;equation;typeof;codomain]]);;
