(* The work list uses 32 bits for the identifier and 32 for the task kind.
   Both stacks grow upwards. Newest items appear first in HOL lists. *)
needs "../outer-proof/scheme_return.ml";;
needs "../../proof/seal_logic.ml";;

needs "../outer-proof/auxiliary_bytes.ml";;

let HT_SEAL_EXEC = X86_MK_EXEC_RULE ht_seal_mc;;


let ht_seal_id = new_definition
 `ht_seal_id (w:int64):int64 = word_zx (word_zx w:int32)`;;

let ht_seal_word = new_definition
 `ht_seal_word (k:int64) (i:int64) = word_add (word_shl k 32) i`;;

let HT_SEAL_UNPACK = prove
 (`!k i. val k < 2 EXP 32 /\ val i < 2 EXP 32 ==>
    word_ushr (ht_seal_word k i) 32 = k /\ ht_seal_id (ht_seal_word k i) = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 32 * val(k:int64) + val(i:int64) < 2 EXP 64 /\
                2 EXP 32 * val(k:int64) < 2 EXP 64 /\ val(i:int64) < 2 EXP 64`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_seal_word;ht_seal_id;GSYM VAL_EQ;VAL_WORD_ADD;VAL_WORD_SHL;
     VAL_WORD_USHR;VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_32;MOD_LT;
     MOD_MULT_ADD] THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(i:int64)` THEN ASM_ARITH_TAC);;

let ht_seal_next = new_definition
 `ht_seal_next pc k i s <=>
    read RIP s = word(pc+33) /\ read R9 s = k /\ read R8 s = i`;;

let ht_seal_ro = new_definition
 `ht_seal_ro = MAYCHANGE [RIP;RAX;R8;R9;R10;R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SEAL_SAVE = prove
 (`!s t. ht_seal_ro s t ==> ht_poly_saved s t`,
  REWRITE_TAC[ht_seal_ro;ht_poly_saved] THEN HT_READ_FRAME_TAC);;

let ht_seal_pop = new_definition
 `ht_seal_pop = MAYCHANGE [RIP;R8;R9;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SEAL_POP = prove
 (`!pc w d i. d < 196608 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_seal_mc /\ read RIP s = word(pc+384) /\
          read R14 s = word(SUC d) /\ read R15 s = w /\
          read (memory :> bytes64 (ht_cell w d)) s = i)
     (\s. ht_seal_next pc (word_ushr i 32) (ht_seal_id i) s /\ read R14 s = word d)
     ht_seal_pop`,
  REWRITE_TAC[ht_seal_pop;ht_seal_next;SOME_FLAGS;ht_cell;ht_seal_id] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ ~(word(SUC d):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `d < 196608 ==> d < 2 EXP 64 /\ SUC d < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SEAL_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(d+1)) (word 1):int64 = word d`]) THEN
  X86_STEPS_TAC HT_SEAL_EXEC (4--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
