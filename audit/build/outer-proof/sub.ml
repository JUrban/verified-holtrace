(* Queue variable-length theorem substitution records. *)
needs "../outer-proof/positions.ml";;

let ht_sub_mc = define_assert_from_elf "ht_sub_mc" "../sub.o"
 ([0x48;0x83;0xfa;0x53;0x74;0x0a;0x48;0x83;0xfa;0x54;0x0f;0x85;
   0x28;0x02;0x00;0x00;0x48;0x83;0xbb;0x98;0x00;0x00;0x00;0x00;
   0x0f;0x85;0x80;0x00;0x00;0x00;0x52;0x48;0x8d;0x04;0x37;0x50;
   0x48;0x8b;0x8b;0xb0;0x00;0x00;0x00;0x48;0x8b;0x93;0x90;0x00;
   0x00;0x00;0xe8;0xcf;0x00;0x00;0x00;0x5f;0x48;0x83;0xfa;0xff;
   0x74;0x5f;0x48;0x29;0xd7;0x48;0x89;0xd6;0x48;0x8b;0x4b;0x68;
   0x48;0x83;0x3c;0x24;0x53;0x48;0x0f;0x44;0x8b;0x80;0x00;0x00;
   0x00;0x48;0x8b;0x93;0x90;0x00;0x00;0x00;0x4c;0x8b;0x83;0x20;
   0x01;0x00;0x00;0x4c;0x8b;0x8b;0x28;0x01;0x00;0x00;0x50;0xe8;
   0x31;0x00;0x00;0x00;0x59;0x5a;0x48;0x0f;0xba;0xe0;0x00;0x72;
   0x25;0x48;0x89;0x93;0x98;0x00;0x00;0x00;0x48;0x89;0x8b;0xa0;
   0x00;0x00;0x00;0x31;0xc9;0x48;0x89;0x8b;0xa8;0x00;0x00;0x00;
   0x48;0x89;0x83;0x30;0x01;0x00;0x00;0xb8;0x01;0x00;0x00;0x00;
   0xc3;0x5a;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_sequence_mc))));;

let HT_SUB_EXEC = X86_MK_EXEC_RULE ht_sub_mc;;

let HT_SUB = prove
 (`!k pc. ensures x86
      (\s. bytes_loaded s (word pc) ht_sub_mc /\
           read RIP s = word pc /\ read RDX s = k)
      (\s. read RIP s = word(pc + (if k = word 83 \/ k = word 84 then 16 else 568)))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SUB_EXEC [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `k:int64 = word 83` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SUB_EXEC [2] THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_SUB_EXEC [3] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ]) THEN
  ASM_CASES_TAC `k:int64 = word 84` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SUB_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;


let HT_SUB_RESULT = prove
 (`!n cap xs base s. cap <= 2 EXP 61 /\
    ht_series_result base (ht_series_out n cap [] xs) s ==>
    bit 0 (read RAX s) \/
    ~bit 0 (read RAX s) /\ ?ps. ht_abs_pairs n ps xs /\ LENGTH (ht_pair_ids ps) <= cap /\
     read RAX s = word(LENGTH(ht_pair_ids ps)) /\
     ht_arena base (REVERSE (MAP word (ht_pair_ids ps))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_SEQUENCE_RESULT) THEN
  ASM_CASES_TAC `bit 0 (read RAX s)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "error") (LABEL_TAC "success")) THEN
  SUBGOAL_THEN `~(read RAX s = word 18446744073709551615)` MP_TAC THENL
   [DISCH_THEN (fun th -> UNDISCH_TAC `~bit 0 (read RAX s)` THEN REWRITE_TAC[th]) THEN
    CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  USE_THEN "error" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ids:num list` (fun th ->
    STRIP_ASSUME_TAC th THEN USE_THEN "success" (fun h -> STRIP_ASSUME_TAC(MATCH_MP h th)))) THEN
  SUBGOAL_THEN `EVEN (LENGTH(ids:num list))` ASSUME_TAC THENL
   [UNDISCH_TAC `~bit 0 (read RAX s)` THEN
    ASM_REWRITE_TAC[BIT_WORD;DIMINDEX_64;EXP;DIV_1;GSYM NOT_EVEN] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ps:(num#num)list` SUBST_ALL_TAC o MATCH_MP HT_EVEN_IDS) THEN
  EXISTS_TAC `ps:(num#num)list` THEN ASM_REWRITE_TAC[GSYM HT_PAIR_IDS]);;
