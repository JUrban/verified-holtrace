(* The companion table is in the same newest-first order as D
   references. Its name slices point into the immutable input. *)
needs "../../proof/acheck.ml";;

let ht_bij_text = new_definition
 `ht_bij_text rs name a len s <=>
    ?bs. MEM (a,LENGTH bs) rs /\ LENGTH bs < 2 EXP 64 /\
         len = word(LENGTH bs):int64 /\ ht_symbol (MAP val bs) = SOME name /\ ht_input s a bs`;;

let ht_bij_row = new_recursive_definition ht_entry_RECURSION
 `(ht_bij_row rs prior tms q (HDefine n t) s <=> F) /\
  (ht_bij_row rs prior tms q (HSubset name k a r vs pred) s <=>
    MEM (q,64) rs /\
    ht_bij_text rs a (read (memory :> bytes64 q) s)
      (read (memory :> bytes64 (word_add q (word 8))) s) s /\
    ht_bij_text rs r (read (memory :> bytes64 (word_add q (word 32))) s)
      (read (memory :> bytes64 (word_add q (word 40))) s) s /\
    ht_slot tms (val(read (memory :> bytes64 (word_add q (word 16))) s)) pred /\
    prior (val(read (memory :> bytes64 (word_add q (word 48))) s)) (ht_tyapp k (MAP Tyvar vs)) /\
    prior (val(read (memory :> bytes64 (word_add q (word 24))) s))
      (Fun (domain (typeof pred)) (ht_tyapp k (MAP Tyvar vs))) /\
    prior (val(read (memory :> bytes64 (word_add q (word 56))) s))
      (Fun (ht_tyapp k (MAP Tyvar vs)) (domain (typeof pred))))`;;

let ht_bij_store = new_recursive_definition list_RECURSION
 `(ht_bij_store rs prior tms q [] s <=> T) /\
  (ht_bij_store rs prior tms q (CONS d ds) s <=>
    ht_bij_row rs prior tms q d s /\
    ht_bij_store rs prior tms (word_add q (word 64)) ds s)`;;

let HT_BIJ_TEXT_KEEP = prove
 (`!rs a len name s t. ht_agrees rs s t /\ ht_bij_text rs name a len s ==>
    ht_bij_text rs name a len t`,
  REWRITE_TAC[ht_bij_text] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `bs:byte list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_AGREE_INPUT THEN
  MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_BIJ_ROW_FOOTPRINT = prove
 (`!rs prior tms q d. ht_footprint rs (ht_bij_row rs prior tms q d)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_footprint;ht_bij_row] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    let w = REWRITE_RULE[ht_same_words] (MATCH_MP HT_AGREE_WORDS (CONJ h g)) in
    MAP_EVERY (fun i -> ASSUME_TAC (REWRITE_RULE[WORD_ADD_0;ARITH] (SPEC i w)))
     [`0`;`8`;`16`;`24`;`32`;`40`;`48`;`56`])) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_BIJ_TEXT_KEEP THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_BIJ_FOOTPRINT = prove
 (`!ds rs prior tms q. ht_footprint rs (ht_bij_store rs prior tms q ds)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_footprint;ht_bij_store] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[ht_footprint] HT_BIJ_ROW_FOOTPRINT);
    FIRST_X_ASSUM (MATCH_MP_TAC o REWRITE_RULE[ht_footprint])] THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_BIJ_TEXT_EXTEND = prove
 (`!rs more name a len s. ht_bij_text rs name a len s /\ (!x. MEM x rs ==> MEM x more)
    ==> ht_bij_text more name a len s`,
  REWRITE_TAC[ht_bij_text] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `bs:byte list` THEN ASM_SIMP_TAC[]);;

let HT_BIJ_EXTEND = prove
 (`!ds rs prior tms q s more types ext.
    ht_bij_store rs prior tms q ds s /\
    (!x. MEM x rs ==> MEM x more) /\ (!i x. prior i x ==> types i x) /\
    (!i x. ht_slot tms i x ==> ht_slot ext i x) ==>
    ht_bij_store more types ext q ds s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_bij_store] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_bij_row] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIJ_TEXT_EXTEND THEN EXISTS_TAC `rs:(int64#num)list`;
    MATCH_MP_TAC HT_BIJ_TEXT_EXTEND THEN EXISTS_TAC `rs:(int64#num)list`;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`prior:num->type->bool`;`tms:term list`]] THEN
  ASM_REWRITE_TAC[]);;

let HT_CATALOG_EXTEND = prove
 (`!ds rs prior p s more types.
    ht_catalog rs prior p ds s /\ (!x. MEM x rs ==> MEM x more) /\ (!i x. prior i x ==> types i x)
    ==> ht_catalog more types p ds s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_catalog] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC (SPECL [`[h:string#num#num]`;`rs:(int64#num)list`;`prior:num->type->bool`;
      `types:num->type->bool`;`p:int64`;`s:x86state`] HT_B_CATALOG_MONO) THEN
    ASM_REWRITE_TAC[ht_catalog] THEN SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`prior:num->type->bool`] THEN ASM_REWRITE_TAC[]]);;

let HT_BIJ_EL = prove
 (`!ds rs prior tms q s i. ht_bij_store rs prior tms q ds s /\ i < LENGTH ds ==>
    ht_bij_row rs prior tms (word_add q (word(64*i))) (EL i ds) s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_bij_store;LENGTH;LT] THEN REPEAT GEN_TAC THEN
  SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [SIMP_TAC[EL;HD;MULT_CLAUSES;WORD_ADD_0];ALL_TAC] THEN
  REWRITE_TAC[EL;TL;ARITH_RULE `64*SUC i = 64 + 64*i`;WORD_ADD;WORD_ADD_ASSOC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_BIJ_SCHEMES = prove
 (`!ds name k a r vs pred.
    MEM (HSubset name k a r vs pred) (FILTER ht_subset_entry ds) ==>
    MEM (a,Fun (domain (typeof pred)) (ht_tyapp k (MAP Tyvar vs))) (ht_symbols ds) /\
    MEM (r,Fun (ht_tyapp k (MAP Tyvar vs)) (domain (typeof pred))) (ht_symbols ds)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM_FILTER;MEM;ht_symbols;MEM_APPEND] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THENL
   [REWRITE_TAC[ht_schemes;MEM];FIRST_X_ASSUM (MP_TAC o SPEC_ALL o check(is_forall o concl)) THEN
    ASM_REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[]]);;

let HT_BIJ_GROW = prove
 (`!ds rs prior tms q s tm.
    ht_bij_store rs prior tms q ds s ==> ht_bij_store rs prior (CONS tm tms) q ds s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_BIJ_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`prior:num->type->bool`;`tms:term list`] THEN
  ASM_SIMP_TAC[HT_SLOT_EXTEND]);;
