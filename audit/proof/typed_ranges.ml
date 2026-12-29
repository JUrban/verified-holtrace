(* The operator directory and the two bijections grow downwards. A
   name can point into an earlier input record. The enclosing ranges
   provide one separation proof for all such references. *)
needs "../../proof/typed_manifest.ml";;

let ht_td_span = new_definition
 `ht_td_span (a:int64) bs ind p q n =
    [(a,LENGTH(bs:byte list));(ind,3);(p,32 * SUC n);(q,64 * n)]`;;

let ht_td_ranges = new_definition
 `ht_td_ranges a bs ind opbase bijbase cap ds p q rs <=>
    let n = LENGTH(FILTER ht_subset_entry ds) in
    word_add p (word(32*n)):int64 = opbase /\
    word_add q (word(64*n)):int64 = bijbase /\
    SUC n <= cap /\ cap + 2 < 2 EXP 64 /\
    (!writes. ALLPAIRS nonoverlapping (ht_td_span a bs ind p q n) writes ==>
              ALLPAIRS nonoverlapping rs writes)`;;

let HT_TD_RANGES_START = prove
 (`!a bs ind p q cap. 1 <= cap /\ cap + 2 < 2 EXP 64 ==>
    ht_td_ranges a bs ind p q cap [] p q [(p,32);(ind,3)]`,
  REWRITE_TAC[ht_td_ranges;LET_DEF;LET_END_DEF;FILTER;LENGTH;ht_td_span;ALLPAIRS;
    WORD_ADD_0;MULT_CLAUSES;ARITH] THEN MESON_TAC[]);;

let HT_TD_RANGES_BOUNDS = prove
 (`!a bs ind opbase bijbase cap ds p q rs.
    ht_td_ranges a bs ind opbase bijbase cap ds p q rs ==>
    LENGTH(ht_operators ds) <= cap /\ cap + 2 < 2 EXP 64 /\
    LENGTH(ht_operators ds) < 2 EXP 64 /\ 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64`,
  REWRITE_TAC[ht_td_ranges;LET_DEF;LET_END_DEF;HT_OI_COUNT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_ARITH_TAC);;

let HT_TD_RANGES_C = prove
 (`!a bs ind opbase bijbase cap ds p q rs n t.
    ht_td_ranges a bs ind opbase bijbase cap ds p q rs ==>
    ht_td_ranges a bs ind opbase bijbase cap (CONS (HDefine n t) ds) p q rs`,
  REWRITE_TAC[ht_td_ranges;FILTER;ht_subset_entry]);;

let HT_TD_PUSH_CLEAR = prove
 (`!writes:(int64#num)list. !p n m.
    ALL (nonoverlapping (p,m * SUC n)) writes ==>
    ALL (nonoverlapping (p,m)) writes /\
    ALL (nonoverlapping (word_add p (word m),m*n)) writes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`writes:(int64#num)list`;`p:int64`;`m+m*n`;`0`;`m:num`] HT_CURSOR_SUB) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_ADD] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `m+m*n` THEN ASM_REWRITE_TAC[LE_REFL]);;

let HT_TD_PUSH_SPAN = prove
 (`!a bs ind p q n writes u input c xs more.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ALLPAIRS nonoverlapping (ht_td_span a bs ind p q (SUC n)) writes ==>
    ALLPAIRS nonoverlapping (ht_td_span a bs ind (word_add p (word 32)) (word_add q (word 64)) n) writes /\
    ALLPAIRS nonoverlapping [(p,32);(q,64);(word_add u (word 1),LENGTH xs)] writes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_span;ALLPAIRS] THEN STRIP_TAC THEN
  REPLICATE_TAC 2 (FIRST_X_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_PUSH_CLEAR)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(input:byte list)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_TAKE_RECORD;HT_TAKE_LINE] o
      check (fun h -> is_eq(concl h) && is_comb(lhs(concl h)))) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC]);;

let HT_TD_RANGES_A = prove
 (`!a bs ind opbase bijbase cap ds p q rs u input c xs more next n k x y vs pred.
    ht_td_ranges a bs ind opbase bijbase cap ds (word_add p (word 32)) (word_add q (word 64)) rs /\
    LENGTH(ht_operators ds) < cap /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_aw_grows rs next p q (word_add u (word 1)) (LENGTH xs)
    ==> ht_td_ranges a bs ind opbase bijbase cap (CONS (HSubset n k x y vs pred) ds) p q next`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_ranges;LET_DEF;LET_END_DEF;FILTER;ht_subset_entry;LENGTH;
    HT_OI_COUNT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;MULT_CLAUSES;ht_aw_grows] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM LE_SUC_LT] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `writes:(int64#num)list` THEN DISCH_TAC THEN
  MP_TAC(INST [`LENGTH(FILTER ht_subset_entry ds)`,`n:num`] (SPEC_ALL HT_TD_PUSH_SPAN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;
