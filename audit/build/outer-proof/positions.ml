(* The same wire-order list supplies a sequent or adjacent substitution pairs. *)
needs "../outer-proof/sequence.ml";;

let ht_reverse_ids = new_definition
 `ht_reverse_ids n ids = MAP (\i. n - 1 - i) ids`;;

let HT_SLOT_LIST_INDICES = prove
 (`!n ids xs. ht_slot_list n xs = SOME ids <=>
    ALL (\i. i < n) ids /\ ht_indices n (ht_reverse_ids n ids) xs []`,
  GEN_TAC THEN REWRITE_TAC[HT_SLOT_LIST;ht_reverse_ids] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_stream;MAP;ALL;ht_indices;HT_DECODE_SLOT] THEN
  MESON_TAC[HT_ABS_DISTANCE;HT_ABS_INDEX;ht_distance;HT_TO_ABS;
    ARITH_RULE `x < n ==> n - 1 - (n - 1 - x) = x`]);;

let HT_INDICES_SLOTS = prove
 (`!n ids xs. ht_indices n ids xs [] ==>
     ht_slot_list n xs = SOME(ht_reverse_ids n ids) /\
     ht_reverse_ids n (ht_reverse_ids n ids) = ids`,
  GEN_TAC THEN REWRITE_TAC[HT_SLOT_LIST;ht_reverse_ids] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_indices;ht_stream;MAP;HT_DECODE_SLOT;CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TO_ABS) THEN
  ASM_MESON_TAC[ARITH_RULE `i < n ==> n - 1 - (n - 1 - i) = i`]);;


let HT_CLAIM_SLOTS = prove
 (`!tms:A list. !xs h p. ht_claim tms (CONS 116 xs) h p <=>
    ?ids. ht_slot_list (LENGTH tms) xs = SOME ids /\
          MAP (\i. EL (LENGTH tms - 1 - i) tms) ids = APPEND h [p]`,
  REWRITE_TAC[ht_claim;CONS_11;UNWIND_THM1;UNWIND_THM2] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `ids:num list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ht_reverse_ids (LENGTH (tms:A list)) ids` THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDICES_SLOTS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `MAP (\i. EL i (tms:A list)) ids = APPEND h [p]` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
     [GSYM (ASSUME `ht_reverse_ids (LENGTH (tms:A list)) (ht_reverse_ids (LENGTH tms) ids) = ids`)] THEN
    REWRITE_TAC[ht_reverse_ids;GSYM MAP_o;o_DEF];
    DISCH_THEN(X_CHOOSE_THEN `ids:num list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ht_reverse_ids (LENGTH (tms:A list)) ids` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HT_SLOT_LIST_INDICES];ALL_TAC] THEN
    ASM_REWRITE_TAC[ht_reverse_ids;GSYM MAP_o;o_DEF]]);;

let ht_pair_ids = new_recursive_definition list_RECURSION
 `(ht_pair_ids [] = []) /\
  (ht_pair_ids (CONS (p:num#num) ps) = CONS (FST p) (CONS (SND p) (ht_pair_ids ps)))`;;

let HT_PAIR_IDS = prove
 (`!n ps xs. ht_slot_list n xs = SOME(ht_pair_ids ps) <=> ht_abs_pairs n ps xs`,
  GEN_TAC THEN REWRITE_TAC[HT_SLOT_LIST] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_pair_ids;ht_stream;HT_DECODE_SLOT;ht_abs_pairs] THEN MESON_TAC[]);;

let HT_PAIR_LENGTH = prove
 (`!ps. LENGTH(ht_pair_ids ps) = 2 * LENGTH ps`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_pair_ids;LENGTH] THEN ARITH_TAC);;

let HT_EVEN_IDS = prove
 (`!ids:num list. EVEN (LENGTH ids) ==> ?ps. ids = ht_pair_ids ps`,
  GEN_TAC THEN WF_INDUCT_TAC `LENGTH(ids:num list)` THEN
  MP_TAC(ISPEC `ids:num list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `h:num` (X_CHOOSE_THEN `t:num list` SUBST_ALL_TAC))) THENL
   [DISCH_TAC THEN EXISTS_TAC `[]:(num#num)list` THEN REWRITE_TAC[ht_pair_ids];ALL_TAC] THEN
  MP_TAC(ISPEC `t:num list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `h':num` (X_CHOOSE_THEN `t':num list` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[LENGTH;EVEN] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `t':num list`) THEN
  ASM_REWRITE_TAC[LENGTH;ARITH_RULE `n < SUC (SUC n)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:(num#num)list` SUBST1_TAC) THEN
  EXISTS_TAC `CONS (h:num,h':num) ps` THEN REWRITE_TAC[ht_pair_ids]);;

let HT_SLOT_PAIRS = prove
 (`!n xs ids. ht_slot_list n xs = SOME ids /\ EVEN (LENGTH ids) <=>
     ?ps. ht_abs_pairs n ps xs /\ ids = ht_pair_ids ps`,
  REWRITE_TAC[GSYM HT_PAIR_IDS] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[HT_EVEN_IDS];
    DISCH_THEN(X_CHOOSE_THEN `ps:(num#num)list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[HT_PAIR_LENGTH;EVEN_MULT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let HT_SUB_PACKET = prove
 (`!nt nm n k args x ids. k = 83 \/ k = 84 ==>
     ((?rest. ht_decode_slot n args = SOME(x,rest) /\
              ht_slot_list (if k = 83 then nm else nt) rest = SOME ids) /\
        EVEN (LENGTH ids) <=>
      ?ps. ht_packet nt nm n k args x 0 ps /\ ids = ht_pair_ids ps)`,
  REWRITE_TAC[ht_packet;HT_DECODE_SLOT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ARITH_EQ] THEN
  MESON_TAC[HT_SLOT_PAIRS]);;
