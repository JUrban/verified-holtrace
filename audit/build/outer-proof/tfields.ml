(* Constructor inversion for the locally nameless dictionary. *)
needs "../outer-proof/tvariable.ml";;

let HT_TM_ZERO = prove
 (`!named types nodes x t.
    ht_lkey named types nodes x t /\ word_ushr x 62 = word 0 ==>
    ht_lshape named types nodes t 0 (val(word_ushr x 31)) (val(ht_lo31 x))`,
  REWRITE_TAC[ht_lkey] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) MP_TAC) THEN
  SUBGOAL_THEN `tag < 2 EXP 64 /\ a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[HT_UNPACK;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;MOD_0] THEN
  REWRITE_TAC[MOD_0;ARITH_RULE `~(2 EXP 64 = 0)`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[HT_UNPACK;VAL_WORD;DIMINDEX_64;MULT_CLAUSES;ADD_CLAUSES;MOD_LT]);;

let HT_TM_REF = prove
 (`!named types nodes t i j.
    ht_lshape named types nodes t 0 (val(i:int64)) j ==>
    (i = word 0 ==> t = HLeaf(HBound j)) /\
    (~(i = word 0) ==> ?v. t = HLeaf(HFree v) /\ named (val i) v)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRUCT_CASES_TAC (ISPEC `a:ht_local_ref` (cases "ht_local_ref")) THEN
  REWRITE_TAC[ht_lref_shape;VAL_EQ_0] THEN MESON_TAC[]);;

let HT_TM_CONST = prove
 (`!named types nodes t k i j.
    ht_lshape named types nodes t (val(k:int64)) i j /\
    ~(k = word 2) /\ ~(k = word 3) /\ ~(k = word 0) ==>
    ?ty. t = (if i = 0 then HEq ty else HSel ty) /\ types j ty`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[]);;
