(* A common byte comparison and the inductive step for reverse scans. *)
needs "../../proof/index.ml";;

let HT_ON_BYTE = prove
 (`!x:byte. word (val (word_zx x:int64) MOD 256):byte = x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let HT_ON_READ = prove
 (`!n xs s a x. LENGTH xs = n /\ SUC n < 2 EXP 64 /\ ht_input s a (APPEND xs [x]) ==>
    ht_input s a xs /\ read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x`,
  REWRITE_TAC[HT_INPUT_APPEND;HT_INPUT_CONS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `LENGTH (xs:byte list) = n`]) THEN
  ASM_SIMP_TAC[MULT_CLAUSES;VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `SUC n < k ==> n < k`]);;

let HT_MF_SNOC = prove
 (`!xs ys (x:byte) y. APPEND xs [x] = APPEND ys [y] <=> x = y /\ xs = ys`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN (MP_TAC o AP_TERM `REVERSE:byte list->byte list`) THEN
    REWRITE_TAC[REVERSE_APPEND;REVERSE;APPEND;CONS_11] THEN MESON_TAC[REVERSE_REVERSE];
    SIMP_TAC[]]);;
