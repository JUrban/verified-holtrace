(* The caller can safely use a successful result as a lookup distance. *)
needs "../../proof/index.ml";;
let ht_id_contract = new_definition
 `ht_id_contract count xs s <=>
   (read RDX s = word 18446744073709551615 <=> ~(?i ys. ht_index count xs i ys)) /\
   (!i ys. ht_index count xs i ys ==>
       val(read RAX s) = i /\ i < count /\
       val(read RDX s) = LENGTH ys /\ LENGTH ys < LENGTH xs)`;;

let HT_ID_RESULT = prove
 (`!count xs s. LENGTH xs < 2 EXP 64 - 1 /\ count < 2 EXP 64 /\
               ht_id_result (ht_read_index count xs) s ==>
               ht_id_contract count xs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_id_contract] THEN
  ASM_CASES_TAC `?i ys. ht_index count xs i ys` THENL
   [FIRST_ASSUM (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THEN
    SUBGOAL_THEN `ht_read_index count xs = SOME(i,ys)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[HT_READ_INDEX];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX) THEN
    ASM_REWRITE_TAC[ht_id_result] THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(ys:num list) < 2 EXP 64 /\ i < 2 EXP 64`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN ASM_MESON_TAC[HT_INDEX_UNIQUE]];
    SUBGOAL_THEN `ht_read_index count xs = NONE` ASSUME_TAC THENL
     [UNDISCH_TAC `~(?i ys. ht_index count xs i ys)` THEN
      REWRITE_TAC[GSYM HT_READ_INDEX] THEN
      SPEC_TAC(`ht_read_index count xs`,`p:(num#num list)option`) THEN
      MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[ht_id_result] THEN ASM_MESON_TAC[]]]);;

let HT_INDEX_CONTRACT = prove
 (`!bs a tbl count pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ count < 2 EXP 64
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_index_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word count] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_contract count (MAP val bs) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_id_result (ht_read_index count (MAP val (bs:byte list))) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_ID_RESULT THEN ASM_REWRITE_TAC[LENGTH_MAP];
    MATCH_MP_TAC HT_INDEX_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
