(* The inner loop skips rows of different lengths. On a length match
   it must find a differing byte to continue. *)
needs "../../proof/manifest_names.ml";;

let ht_mf_pair = new_definition
 `ht_mf_pair = MAYCHANGE [RIP;R14;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_mf_more = new_definition
 `ht_mf_more = MAYCHANGE [RIP;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_MF_PAIR_KEEP = prove
 (`!s t. ht_mf_pair s t ==> ht_mf_inner s t`,
  REWRITE_TAC (ht_mf_pair::ht_mf_frames) THEN HT_READ_FRAME_TAC);;

let HT_MF_MORE_KEEP = prove
 (`!s t. ht_mf_more s t ==> ht_mf_outer s t`,
  REWRITE_TAC (ht_mf_more::ht_mf_frames) THEN HT_READ_FRAME_TAC);;

let HT_MF_COUNT = prove
 (`!n. SUC n < 2 EXP 64 ==> ~(word(SUC n):int64 = word 0)`,
  SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC;VAL_WORD_0]);;

let HT_MF_SIZE = prove
 (`!m n. m < 2 EXP 64 /\ n < 2 EXP 64 ==> (word m:int64 = word n <=> m = n)`,
  SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT]);;

let ht_mf_pair_spec =
 `!pc p n m d b.
    SUC n < 2 EXP 64 /\ m < 2 EXP 64 /\ d < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc+66) /\ read R10 s = p /\ read R11 s = word(SUC n) /\
          read RBP s = word m /\ read (memory :> bytes64 p) s = b /\
          read (memory :> bytes64 (word_add p (word 8))) s = word d)
     (\s. if d = m then read RIP s = word(pc+83) /\ read R14 s = b /\ read RCX s = word m
          else read RIP s = word(pc+105))
     ht_mf_pair`;;

let HT_MF_PAIR = prove
 (ht_mf_pair_spec,
  REWRITE_TAC[ht_mf_pair;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MF_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_MF_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;
    MATCH_MP (SPECL [`d:num`;`m:num`] HT_MF_SIZE)
      (CONJ (ASSUME `d < 2 EXP 64`) (ASSUME `m < 2 EXP 64`))]) THEN
  ht_mf_branch `d:num = m` 4 THENL [X86_STEPS_TAC HT_MF_EXEC [5;6];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MF_NEXT = prove
 (`!pc p n. ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc+105) /\ read R10 s = p /\ read R11 s = word(SUC n))
     (\s. read RIP s = word(pc+66) /\ read R10 s = word_add p (word 48) /\ read R11 s = word n)
     ht_mf_more`,
  REWRITE_TAC[ht_mf_more;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MF_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_MF_AGAIN = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+66) /\ read R11 s = word 0)
     (\s. read RIP s = word(pc+14)) ht_mf_more`,
  REWRITE_TAC[ht_mf_more;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MF_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
