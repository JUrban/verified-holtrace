(* The stamps of inactive cells can be arbitrary earlier epochs. An
   active cell is exactly a nonzero assignment. The trailing list and
   table pages outside the recorded lengths need no clearing. *)
needs "../../proof/bin_match_meaning.ml";;
needs "../../proof/bin_match_write.ml";;

let ht_mm_array = new_recursive_definition list_RECURSION
 `(ht_mm_array ctx base [] (s:x86state) <=> T) /\
  (ht_mm_array ctx base (CONS i l) s <=>
     read (memory :> bytes32 (ht_mm_list ctx (word(LENGTH l)) base)) s = i /\
     ht_mm_array ctx base l s)`;;

let ht_mm_cell = new_definition
 `ht_mm_cell ctx st (m:int32->int32) i (s:x86state) <=>
    val (read (memory :> bytes32 (ht_mm_slot ctx i 0)) s) <= val (st:int32) /\
    (read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = st <=> ~(m i = word 0)) /\
    (~(m i = word 0) ==> read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = m i)`;;

let ht_mm_mem = new_definition
 `ht_mm_mem ctx st mask b s <=>
    read (memory :> bytes64 ctx) s = mask /\
    read (memory :> bytes64 (word_add ctx (word 8))) s = ht_mb_values b /\
    read (memory :> bytes64 (word_add ctx (word 16))) s = ht_mb_binders b /\
    read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
    read (memory :> bytes32 (word_add ctx (word 28))) s = word(LENGTH(ht_mb_bound b)) /\
    read (memory :> bytes32 (word_add ctx (word 32))) s = word(LENGTH(ht_mb_passed b)) /\
    LENGTH(ht_mb_bound b) <= 65536 /\ LENGTH(ht_mb_passed b) <= 16384 /\
    ht_mm_array ctx 65600 (ht_mb_bound b) s /\ ht_mm_array ctx 64 (ht_mb_passed b) s /\
    (!i. val i < 134217728 ==> ht_mm_cell ctx st (ht_mb_map b) i s)`;;

let ht_mm_set_writes = new_definition
 `ht_mm_set_writes ctx i n =
    [(ht_mm_list ctx n 65600,4);(word_add ctx (word 28),4);
     (ht_mm_slot ctx i 0,8);(word_add ctx (word 8),8)]`;;

let ht_mm_pass_writes = new_definition
 `ht_mm_pass_writes ctx n =
    [(ht_mm_list ctx n 64,4);(word_add ctx (word 32),4);(word_add ctx (word 16),8)]`;;

let HT_MM_SET_KEEP = prove
 (`!ctx i n s t. ht_mm_set_frame ctx i n s t ==>
    ht_bin_preserve (ht_mm_set_writes ctx i n) s t`,
  REWRITE_TAC[ht_mm_set_frame;ht_mm_set_writes;ht_match_regs;ht_mm_slot;ht_mm_list] THEN
  HT_BIN_PRESERVE_TAC);;

let HT_MM_PASS_KEEP = prove
 (`!ctx n s t. ht_mm_pass_frame ctx n s t ==>
    ht_bin_preserve (ht_mm_pass_writes ctx n) s t`,
  REWRITE_TAC[ht_mm_pass_frame;ht_mm_pass_writes;ht_match_regs;ht_mm_list] THEN
  HT_BIN_PRESERVE_TAC);;

let HT_MM_LENGTH = prove
 (`!n. n <= 65536 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;

let HT_MM_SET_SPACE = prove
 (`!ctx i k. val i < 134217728 /\ k < 65536 ==>
    let ws = ht_mm_set_writes ctx i (word k) in
    ALL (nonoverlapping (ctx,8)) ws /\
    ALL (nonoverlapping (word_add ctx (word 16),8)) ws /\
    ALL (nonoverlapping (word_add ctx (word 24),4)) ws /\
    ALL (nonoverlapping (word_add ctx (word 32),4)) ws /\
    (!a. a < k ==> ALL (nonoverlapping (ht_mm_list ctx (word a) 65600,4)) ws) /\
    (!a. a < 16384 ==> ALL (nonoverlapping (ht_mm_list ctx (word a) 64,4)) ws) /\
    (!j. val j < 134217728 /\ ~(j = i) ==>
       ALL (nonoverlapping (ht_mm_slot ctx j 0,4)) ws /\
       ALL (nonoverlapping (ht_mm_slot ctx j 4,4)) ws)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;ht_mm_set_writes;ht_mm_list;ht_mm_slot;ALL;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word k:int32) = k` SUBST1_TAC THENL
   [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `val(word a:int32) = a` SUBST1_TAC THENL
     [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC];
    SUBGOAL_THEN `val(word a:int32) = a` SUBST1_TAC THENL
     [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC];
    SUBGOAL_THEN `val(j:int32) + 1 <= val(i:int32) \/ val i + 1 <= val j` DISJ_CASES_TAC THENL
     [REWRITE_TAC[ARITH_RULE `a+1 <= b \/ b+1 <= a <=> ~(a = b)`;VAL_EQ] THEN
      ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC]] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_MM_PASS_SPACE = prove
 (`!ctx k. k < 16384 ==>
    let ws = ht_mm_pass_writes ctx (word k) in
    ALL (nonoverlapping (ctx,8)) ws /\
    ALL (nonoverlapping (word_add ctx (word 8),8)) ws /\
    ALL (nonoverlapping (word_add ctx (word 24),4)) ws /\
    ALL (nonoverlapping (word_add ctx (word 28),4)) ws /\
    (!a. a < 65536 ==> ALL (nonoverlapping (ht_mm_list ctx (word a) 65600,4)) ws) /\
    (!a. a < k ==> ALL (nonoverlapping (ht_mm_list ctx (word a) 64,4)) ws) /\
    (!j. val j < 134217728 ==>
       ALL (nonoverlapping (ht_mm_slot ctx j 0,4)) ws /\
       ALL (nonoverlapping (ht_mm_slot ctx j 4,4)) ws)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;ht_mm_pass_writes;ht_mm_list;ht_mm_slot;ALL;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word k:int32) = k` SUBST1_TAC THENL
   [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `val(word a:int32) = a` SUBST1_TAC THENL
     [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC];
    SUBGOAL_THEN `val(word a:int32) = a` SUBST1_TAC THENL
     [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;
