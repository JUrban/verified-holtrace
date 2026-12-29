(* The outer loop checks one symbol at a time. Exclude the two
   primitive names only when the length is exactly one. *)
needs "../../proof/manifest_later.ml";;

let ht_mf_open = new_definition
 `ht_mf_open = MAYCHANGE [RIP;R8;R9;RAX;RBP;RCX;R10;R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_MF_OPEN_KEEP = prove
 (`!s t. ht_mf_open s t ==> ht_mf_fixed s t`,
  REWRITE_TAC (ht_mf_open::ht_mf_frames) THEN HT_READ_FRAME_TAC);;

let HT_MF_START = prove
 (`!pc ctx p n. ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word pc /\ read RDX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = n)
     (\s. read RIP s = word(pc+14) /\ read R8 s = p /\ read R9 s = n)
     ht_mf_open`,
  REWRITE_TAC[ht_mf_open;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MF_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MF_DONE = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+14) /\ read R9 s = word 0)
     (\s. read RIP s = word(pc+114)) ht_mf_open`,
  REWRITE_TAC[ht_mf_open;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MF_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MF_PICK = prove
 (`!pc p n a len. SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+14) /\
          read R8 s = p /\ read R9 s = word(SUC n) /\
          read (memory :> bytes64 p) s = a /\
          read (memory :> bytes64 (word_add p (word 8))) s = len)
     (\s. read RIP s = word(pc+26) /\ read R8 s = p /\ read R9 s = word(SUC n) /\
          read RAX s = a /\ read RBP s = len)
     ht_mf_open`,
  REWRITE_TAC[ht_mf_open;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MF_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC n):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_MF_EXEC (2--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MF_PROGRESS = prove
 (`!pc p n a len. ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+53) /\
          read R8 s = p /\ read R9 s = word(SUC n) /\ read RAX s = a /\ read RBP s = len)
     (\s. read RIP s = word(pc+66) /\ read R8 s = word_add p (word 48) /\ read R9 s = word n /\
          read R10 s = word_add p (word 48) /\ read R11 s = word n /\
          read RAX s = a /\ read RBP s = len)
     ht_mf_open`,
  REWRITE_TAC[ht_mf_open;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MF_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;


let ht_mf_valid = new_definition
 `ht_mf_valid (xs:byte list) <=> ~(xs = []) /\ ~(xs = [word 61]) /\ ~(xs = [word 64])`;;

let HT_MF_ASCII = prove
 (`!x:byte. (word_zx x:int64 = word 61 <=> x = word 61) /\
            (word_zx x:int64 = word 64 <=> x = word 64)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let ht_mf_label_spec =
 `!pc xs a. LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word(pc+26) /\
          read RAX s = a /\ read RBP s = word(LENGTH xs) /\ ht_input s a xs)
     (\s. read RIP s = word(pc+102) \/ read RIP s = word(pc+53) /\ ht_mf_valid xs)
     ht_mf_pair`;;

let HT_MF_LABEL = prove
 (ht_mf_label_spec,
  REWRITE_TAC[ht_mf_pair;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `xs:byte list` list_CASES) THEN
  REWRITE_TAC[HT_INPUT_CONS;LENGTH;ht_mf_valid;NOT_CONS_NIL;CONS_11] THEN DISCH_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MF_EXEC [1;2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_MF_COUNT) THEN
  SUBGOAL_THEN `(word(SUC(LENGTH(t:byte list))):int64 = word 1) <=> t = []` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_MF_SIZE;ARITH;ARITH_RULE `SUC n = 1 <=> n = 0`;LENGTH_EQ_NIL];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MF_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(word(SUC(LENGTH(t:byte list))):int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_MF_EXEC [2;3] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;
     ASSUME `(word(SUC(LENGTH(t:byte list))):int64 = word 1) <=> t = []`]) THEN
  ht_mf_branch `t:byte list = []` 4 THENL
   [X86_STEPS_TAC HT_MF_EXEC [5;6] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MF_ASCII]) THEN
    ht_mf_branch `h:byte = word 61` 7 THENL
     [ALL_TAC;X86_STEPS_TAC HT_MF_EXEC [8] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MF_ASCII]) THEN
      ht_mf_branch `h:byte = word 64` 9];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
