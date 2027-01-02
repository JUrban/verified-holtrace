(* The assignment book survives a descent and changes at just the
   appended list position and, on assignment, the current VM slot. *)
needs "../../proof/bin_match_memory.ml";;

let HT_MM_ARRAY_KEEP = prove
 (`!ctx base ws s t. ht_bin_outside ws s t ==>
    !l. ht_mm_array ctx base l s /\
        (!a. a < LENGTH l ==> ALL (nonoverlapping (ht_mm_list ctx (word a) base,4)) ws)
        ==> ht_mm_array ctx base l t`,
  REWRITE_TAC[ht_bin_outside] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_mm_array;LENGTH;LT_SUC_LE] THEN
  ASM_MESON_TAC[LE_REFL;LT_IMP_LE]);;

let HT_MM_CELL_KEEP = prove
 (`!ctx st m i ws s t.
    ht_bin_outside ws s t /\ ht_mm_cell ctx st m i s /\
    ALL (nonoverlapping (ht_mm_slot ctx i 0,4)) ws /\
    ALL (nonoverlapping (ht_mm_slot ctx i 4,4)) ws
    ==> ht_mm_cell ctx st m i t`,
  REWRITE_TAC[ht_bin_outside;ht_mm_cell] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let ht_mm_new =
 [ht_mb_set;ht_mb_pass;ht_mb_values;ht_mb_binders;ht_mb_bound;ht_mb_passed;ht_mb_map;
  ht_mm_array;LENGTH;ADD1;WORD_ADD];;

let ht_mm_update frame space args =
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mm_mem] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    let keep = MATCH_MP HT_BIN_OUTSIDE (MATCH_MP frame th) in
    ASSUME_TAC keep THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_bin_outside] keep) THEN
    ASSUME_TAC(MATCH_MP HT_MM_ARRAY_KEEP keep)) THEN
  MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] (SPECL args space)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC ht_mm_new THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  TRY (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
       FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let HT_MM_MEM_SET = prove
 (`!ctx st mask b i j f s t.
    ht_mm_mem ctx st mask b s /\ val i < 134217728 /\
    LENGTH(ht_mb_bound b) < 65536 /\ ~(j = word 0) /\
    ht_mm_set_frame ctx i (word(LENGTH(ht_mb_bound b))) s t /\
    read (memory :> bytes32 (ht_mm_list ctx (word(LENGTH(ht_mb_bound b))) 65600)) t = i /\
    read (memory :> bytes32 (word_add ctx (word 28))) t =
      word_add (word(LENGTH(ht_mb_bound b))) (word 1) /\
    read (memory :> bytes32 (ht_mm_slot ctx i 0)) t = st /\
    read (memory :> bytes32 (ht_mm_slot ctx i 4)) t = j /\
    read (memory :> bytes64 (word_add ctx (word 8))) t = word_or (ht_mb_values b) f
    ==> ht_mm_mem ctx st mask (ht_mb_set b i j f) t`,
  ht_mm_update HT_MM_SET_KEEP HT_MM_SET_SPACE
    [`ctx:int64`;`i:int32`;`LENGTH(ht_mb_bound b)`] THEN
  X_GEN_TAC `k:int32` THEN DISCH_TAC THEN ASM_CASES_TAC `(k:int32) = i` THENL
   [ASM_REWRITE_TAC[ht_mm_cell;LE_REFL];
    FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `val(k:int32) < 134217728`))) THEN
    REWRITE_TAC[ht_mm_cell] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ALL (nonoverlapping (ht_mm_slot ctx k 0,4)) (ht_mm_set_writes ctx i (word(LENGTH(ht_mb_bound b)))) /\
      ALL (nonoverlapping (ht_mm_slot ctx k 4,4)) (ht_mm_set_writes ctx i (word(LENGTH(ht_mb_bound b))))`
     STRIP_ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ASM_SIMP_TAC[]]]);;

let HT_MM_MEM_PASS = prove
 (`!ctx st mask b i f s t.
    ht_mm_mem ctx st mask b s /\ LENGTH(ht_mb_passed b) < 16384 /\
    ht_mm_pass_frame ctx (word(LENGTH(ht_mb_passed b))) s t /\
    read (memory :> bytes32 (ht_mm_list ctx (word(LENGTH(ht_mb_passed b))) 64)) t = i /\
    read (memory :> bytes32 (word_add ctx (word 32))) t =
      word_add (word(LENGTH(ht_mb_passed b))) (word 1) /\
    read (memory :> bytes64 (word_add ctx (word 16))) t = word_or (ht_mb_binders b) f
    ==> ht_mm_mem ctx st mask (ht_mb_pass b i f) t`,
  ht_mm_update HT_MM_PASS_KEEP HT_MM_PASS_SPACE
    [`ctx:int64`;`LENGTH(ht_mb_passed b)`] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_MM_CELL_KEEP THEN
  MAP_EVERY EXISTS_TAC [`ht_mm_pass_writes ctx (word(LENGTH(ht_mb_passed b)))`;`s:x86state`] THEN
  ASM_SIMP_TAC[]);;

let HT_MM_MEM_KEEP = prove
 (`!ctx st mask b ws s t.
    ht_mm_mem ctx st mask b s /\ ht_bin_preserve ws s t /\
    ALL (nonoverlapping (ctx,1074069568)) ws
    ==> ht_mm_mem ctx st mask b t`,
  REWRITE_TAC[ht_mm_mem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    let keep = MATCH_MP HT_BIN_OUTSIDE th in
    ASSUME_TAC keep THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_bin_outside] keep) THEN
    ASSUME_TAC(MATCH_MP HT_MM_ARRAY_KEEP keep)) THEN
  SUBGOAL_THEN
   `!i n. i+n <= 1074069568 ==> ALL (nonoverlapping (word_add (ctx:int64) (word i),n)) ws`
   ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `1074069568` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ctx:int64,8)) ws` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o SPECL [`0`;`8`]) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0];ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC;
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_MM_CELL_KEEP THEN
    MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`s:x86state`] THEN ASM_SIMP_TAC[]] THEN
  ASM_SIMP_TAC[ht_mm_slot;ht_mm_list;HT_MM_LENGTH] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  TRY ASM_ARITH_TAC THEN
  MP_TAC(ISPECL [`a:num`;`a:num`] (INST_TYPE [`:32`,`:N`] VAL_WORD_LE)) THEN ASM_ARITH_TAC);;
