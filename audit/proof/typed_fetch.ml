(* First reference of a declaration. Return the type, its ID and
   the exact remaining bytes for the opcode-specific reader. *)
needs "../../proof/constructor.ml";;

let HT_TYPED_FETCH = prove
 (`!names types us ks tys bs s.
    ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_entries (ht_type_slot types) us tys /\ LENGTH (bs:byte list) < 2 EXP 64 - 1 /\
    ht_fetch_result tys (ht_read_index (LENGTH tys) (MAP val bs)) s
    ==> (read RDX s = word 18446744073709551615 /\
         (!vs tag. ht_read_tmline us vs (CONS tag (MAP val bs)) = NONE)) \/
        (?y ty ds zs. bs = APPEND ds zs /\
          LENGTH zs < 2 EXP 64 - 1 /\ types y ty /\ y < 2 EXP 31 /\
          read RAX s = word y /\ read RDX s = word(LENGTH zs) /\
          (!vs tag. ht_read_tmline us vs (CONS tag (MAP val bs)) =
                    ht_typed_node vs tag ty (MAP val zs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (us:type list) = LENGTH (tys:int64 list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
  UNDISCH_TAC `ht_fetch_result tys (ht_read_index (LENGTH tys) (MAP val (bs:byte list))) s` THEN
  MP_TAC(ISPEC `ht_read_index (LENGTH(tys:int64 list)) (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[ht_fetch_result;ht_read_tmline;ht_bind] THENL [MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN DISJ2_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_READ_TRAIL) THEN
  MAP_EVERY EXISTS_TAC [`val(EL i (tys:int64 list))`;`EL i (us:type list)`;`ds:byte list`;`zs:byte list`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LENGTH_MAP] o MATCH_MP HT_INDEX o REWRITE_RULE[HT_READ_INDEX]) THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;
                `ks:int64 list`;`tys:int64 list`;`i:num`] HT_TYPE_SLOT_ID) THEN
  ASM_REWRITE_TAC[WORD_VAL;LENGTH_MAP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_TYPED_SPACE = prove
 (`!zs:byte list. LENGTH zs < 2 EXP 64 - 1 ==>
    LENGTH zs < 2 EXP 64 /\
    ~(val(word_sub (word(LENGTH zs)) (word 18446744073709551615):int64) = 0)`,
  REPEAT STRIP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  UNDISCH_TAC `val(word_sub (word(LENGTH (zs:byte list))) (word 18446744073709551615):int64) = 0` THEN
  SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
