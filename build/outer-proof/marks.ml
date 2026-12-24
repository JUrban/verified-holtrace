(* The name interner stores every suffix. Only IDs whose separate
   export slot has been set represent prior theorem names. *)
needs "../outer-proof/slash.ml";;
needs "../../proof/set_stream.ml";;

let ht_mark = new_definition
 `ht_mark ids i s = read (memory :> bytes64 (word_add ids (word (8*i)))) s`;;

let ht_marked = new_definition
 `ht_marked names ids cap ns s <=>
    !x. MEM x ns ==> ?j text. ht_symbol x = SOME text /\
        names j text /\ j <= cap /\ ~(ht_mark ids j s = word 0)`;;

let HT_MARK_FRESH = prove
 (`!names ids cap ns s j text x.
    ht_codes names /\ ht_marked names ids cap ns s /\
    ht_symbol x = SOME text /\ names j text /\ ht_mark ids j s = word 0 ==>
    ~(MEM x ns)`,
  REWRITE_TAC[ht_marked;ht_codes] THEN MESON_TAC[option_INJ]);;

let HT_MARKED_KEEP = prove
 (`!names ids cap ns s t names'.
    ht_marked names ids cap ns s /\ ht_same_words (ids,8*(cap+1)) s t /\
    (!j x. names j x ==> names' j x) ==> ht_marked names' ids cap ns t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_marked;ht_mark;ht_same_words] THEN STRIP_TAC THEN
  X_GEN_TAC `x:num list` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `x:num list` th)
      (ASSUME `MEM (x:num list) ns`))) THEN
  MAP_EVERY EXISTS_TAC [`j:num`;`text:string`] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= cap ==> 8*j+8 <= 8*(cap+1)`]);;

let HT_MARK_ADVANCE = prove
 (`!tys tms db ns pending args i x.
    ht_abs_index (LENGTH db) args i x /\ ~(x = []) /\ ~(MEM x ns) ==>
    ht_set_advance (CONS 47 args) (tys,tms,db,ns,pending) =
       SOME(tys,tms,db,CONS x ns,pending)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_read_name (LENGTH(db:(term list#term)list)) ns (CONS 47 args) = SOME x`
   ASSUME_TAC THENL
   [REWRITE_TAC[HT_READ_NAME] THEN ASM_MESON_TAC[ht_abs_index];
    ASM_REWRITE_TAC[HT_SET_ADVANCE;ht_kind;HD;ARITH_EQ;ht_bind]]);;

let HT_MARK_OTHER = prove
 (`!ctx ids cap i j s t.
    cap < 2 EXP 31 /\ i <= cap /\ j <= cap /\ ~(j = i) /\
    nonoverlapping (ctx,352) (ids,8*(cap+1)) /\
    ht_protected [(word_add ctx (word 320),8); (word_add ids (word (8*i)),8)] s t ==>
    ht_mark ids j t = ht_mark ids j s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_mark] THEN
  let addr = `word_add ids (word (8*j)):int64` in
  MP_TAC(SPECL [`[(word_add ctx (word 320):int64,8); (word_add ids (word (8*i)),8)]`;
    `s:x86state`;`t:x86state`;addr;`8`] HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ALL;ht_same_words] THEN
  ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[WORD_ADD_0;ARITH]);;

let HT_MARK_PUSH = prove
 (`!ctx names ids cap ns s t j x text i.
    cap < 2 EXP 31 /\ j <= cap /\ i + 1 < 2 EXP 64 /\
    nonoverlapping (ctx,352) (ids,8*(cap+1)) /\
    ht_protected [(word_add ctx (word 320),8); (word_add ids (word (8*j)),8)] s t /\
    ht_marked names ids cap ns s /\ ht_symbol x = SOME text /\ names j text /\
    ht_mark ids j t = word(i+1) ==>
    ht_marked names ids cap (CONS x ns) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_marked;MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ht_mark ids j t = word 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;VAL_WORD_0;MOD_LT;DIMINDEX_64] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:num list` THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`j:num`;`text:string`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th -> X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:string` STRIP_ASSUME_TAC)
      (MATCH_MP (SPEC `y:num list` th) (ASSUME `MEM (y:num list) ns`))) THEN
  MAP_EVERY EXISTS_TAC [`k:num`;`u:string`] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `k:num = j` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ctx:int64`;`ids:int64`;`cap:num`;`j:num`;`k:num`;
      `s:x86state`;`t:x86state`] HT_MARK_OTHER) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
