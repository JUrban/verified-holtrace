(* The initial active mask is a superset of every explicit key bit.
   Its last extension precedes the first walk of an implicit pair. *)
needs "../../proof/bin_pair_write.ml";;

let HT_BP_WIDEN = prove
 (`!es bits mask live g b fx. ht_mb_valid es bits mask live g b
    ==> ht_mb_valid es bits (word_or mask fx) live g b`,
  REWRITE_TAC[ht_mb_valid;BIT_WORD_OR_ALT] THEN MESON_TAC[]);;

let HT_BP_MASK_FRAME = prove
 (`!ctx s t.
    (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes64 ctx]) s t
    ==> ht_bin_preserve [(ctx,8)] s t /\ ht_bin_preserve [(ctx,1074069568)] s t /\
        read RSP t = read RSP s`,HT_BIN_PRESERVE_TAC);;

let HT_BP_MEM_MASK = prove
 (`!ctx st mask b next s t.
    ht_mm_mem ctx st mask b s /\ ht_bin_preserve [(ctx,8)] s t /\
    read (memory :> bytes64 ctx) t = next ==> ht_mm_mem ctx st next b t`,
  REWRITE_TAC[ht_mm_mem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    let keep = MATCH_MP HT_BIN_OUTSIDE th in
    ASSUME_TAC keep THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_bin_outside] keep) THEN
    ASSUME_TAC(MATCH_MP HT_MM_ARRAY_KEEP keep)) THEN
  SUBGOAL_THEN
   `!n k. 8 <= k /\ k+n <= 1074069568 ==>
        ALL (nonoverlapping (word_add (ctx:int64) (word k),n)) [(ctx,8)]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC;
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_MM_CELL_KEEP THEN
    MAP_EVERY EXISTS_TAC [`[(ctx:int64,8)]`;`s:x86state`] THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[ht_mm_slot;ht_mm_list] THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HT_MM_LENGTH;ARITH_RULE `a < b /\ b <= 65536 ==> a <= 65536`] THEN
  TRY ASM_ARITH_TAC THEN
  SUBGOAL_THEN `val(word a:int32) = a` SUBST1_TAC THENL
    [MATCH_MP_TAC HT_MM_LENGTH;ALL_TAC] THEN ASM_ARITH_TAC);;

let HT_BP_SET_FRAME = prove
 (`!ctx i k. val i < 134217728 /\ k < 65536 ==> !s t.
    ht_mm_set_frame ctx i (word k) s t ==> read RSP t = read RSP s /\
      ht_bin_preserve [(ctx,1074069568)] s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ht_mm_set_frame;ht_mm_list;ht_mm_slot;ht_match_regs;
               HT_MM_LENGTH;ARITH_RULE `k < 65536 ==> k <= 65536`] THEN HT_BIN_PRESERVE_TAC);;

let HT_BP_STABLE = prove
 (`!pc stack ctx s t.
    nonoverlapping (word pc,LENGTH ht_bin_pair_mc) (ctx,1074069568) /\
    nonoverlapping (stack,8) (ctx,1074069568) /\
    ht_bin_preserve [(ctx,1074069568)] s t /\ bytes_loaded s (word pc) ht_bin_pair_mc
    ==> bytes_loaded t (word pc) ht_bin_pair_mc /\
        read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  ASM_SIMP_TAC[ALL] THEN MATCH_MP_TAC HT_BIN_CODE THEN
  MAP_EVERY EXISTS_TAC [`[(ctx:int64,1074069568)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]);;
