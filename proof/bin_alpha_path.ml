(* The depth counts entries and the hardware counts pairs of words.
   Only marked entries depend on their last eight bytes. *)
needs "../../proof/bin_alpha_logic.ml";;

let ht_alpha_pos = new_definition
 `ht_alpha_pos k:int64 = word(2*k)`;;

let ht_alpha_path = new_recursive_definition list_RECURSION
 `(ht_alpha_path work [] (s:x86state) <=> T) /\
  (ht_alpha_path work (CONS (h:int32#int32#int64) path) s <=>
     read (memory :> bytes32 (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 0)) s = FST h /\
     read (memory :> bytes32 (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 4)) s = FST(SND h) /\
     (bit 31 (FST h) ==>
       read (memory :> bytes64 (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 8)) s = SND(SND h)) /\
     ht_alpha_path work path s)`;;

let HT_ALPHA_DEPTH = prove
 (`!n. n <= 134217728 ==>
    val(ht_alpha_pos n) = 2*n /\ ~(word_add (ht_alpha_pos n) (word 2):int64 = word 0)`,
  REWRITE_TAC[ht_alpha_pos] THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM WORD_ADD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_0] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n <= 134217728 ==> 2*n + 2 < 2 EXP 64`] THEN ARITH_TAC]);;

let HT_ALPHA_POS = prove
 (`ht_alpha_pos 0 = word 0 /\
   (!n. ht_alpha_pos (SUC n) = word_add (ht_alpha_pos n) (word 2))`,
  REWRITE_TAC[ht_alpha_pos;ARITH_RULE `2*SUC n = 2*n + 2`;MULT_CLAUSES;WORD_ADD]);;

let HT_ALPHA_MEM = prove
 (`!s t. ht_alpha_regs s t ==> read memory t = read memory s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_BIN_PRESERVE_NIL THEN
  UNDISCH_TAC `ht_alpha_regs s t` THEN REWRITE_TAC[ht_alpha_regs] THEN HT_BIN_PRESERVE_TAC);;

let HT_ALPHA_PATH_EQ = prove
 (`!work path s t. ht_alpha_path work path s /\ read memory t = read memory s
                 ==> ht_alpha_path work path t`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_alpha_path;READ_COMPONENT_COMPOSE] THEN
  ASM_MESON_TAC[]);;

let HT_ALPHA_PATH_SAME = prove
 (`!work path s t. ht_alpha_path work path s /\ ht_alpha_regs s t
                 ==> ht_alpha_path work path t`,
  MESON_TAC[HT_ALPHA_PATH_EQ;HT_ALPHA_MEM]);;

let HT_ALPHA_OUTSIDE = prove
 (`!work used s t. ht_alpha_push work used s t ==>
    ht_bin_outside [(ht_alpha_slot work used 0,16)] s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_BIN_OUTSIDE THEN
  UNDISCH_TAC `ht_alpha_push work used s t` THEN REWRITE_TAC[ht_alpha_push;ht_alpha_regs;ht_alpha_slot] THEN
  HT_BIN_PRESERVE_TAC);;

let HT_ALPHA_BELOW = prove
 (`!work i k. i < k /\ k < 134217728 ==>
    ALLPAIRS nonoverlapping [(ht_alpha_slot work (ht_alpha_pos i) 0,4);
      (ht_alpha_slot work (ht_alpha_pos i) 4,4);(ht_alpha_slot work (ht_alpha_pos i) 8,8)]
      [(ht_alpha_slot work (ht_alpha_pos k) 0,16)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i <= 134217728 /\ k <= 134217728` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_alpha_slot;ALLPAIRS;ALL;HT_ALPHA_DEPTH;ADD_CLAUSES] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_ALPHA_PATH_BELOW = prove
 (`!work path k s t.
    ht_alpha_path work path s /\ LENGTH path <= k /\ k < 134217728 /\
    ht_alpha_push work (ht_alpha_pos k) s t ==> ht_alpha_path work path t`,
  GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_alpha_path;LENGTH] THEN
  MAP_EVERY X_GEN_TAC [`h:int32#int32#int64`;`tail:(int32#int32#int64)list`] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`work:int64`;`LENGTH(tail:(int32#int32#int64)list)`;`k:num`] HT_ALPHA_BELOW) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[ALLPAIRS] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_ALPHA_OUTSIDE) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `SUC n <= k ==> n <= k`]);;
