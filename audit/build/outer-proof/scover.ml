(* The outer scan, candidate search and call site for one inclusion. *)
needs "../outer-proof/scompare_run.ml";;

let ht_scover_mc = define_assert_from_elf "ht_scover_mc" "../scover.o"
 ([0x4d;0x39;0xd9;0x74;0x21;0x4d;0x89;0xfa;0x4d;0x39;0xf2;0x74;
   0x16;0xe8;0x1a;0x00;0x00;0x00;0x48;0x85;0xc0;0x75;0x06;0x49;
   0x83;0xc2;0x08;0xeb;0xeb;0x49;0x83;0xc1;0x08;0xeb;0xdd;0x31;
   0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_scompare_mc))));;

let ht_scover_head = define_word_list "ht_scover_head"
  (mk_list(fst(chop_list 121 (dest_list(rhs(concl ht_scover_mc)))),`:byte`));;

let HT_SCOVER_EXEC = X86_MK_EXEC_RULE ht_scover_head;;

let ht_cv_ro = new_definition
 `ht_cv_ro =
    MAYCHANGE [RIP;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_cv_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SCOVER_EXEC [n];;

let HT_CV_OUTER = prove
 (`!pc a b x y start rev.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scover_head /\ read RIP s = word pc /\
          ht_sc_cursors a b x y start rev s)
     (\s. read RIP s = word(pc + (if a = x then 38 else 8)) /\
          ht_sc_cursors a (if a = x then b else start) x y start rev s)
     ht_cv_ro`,
  REWRITE_TAC[ht_cv_ro;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCOVER_EXEC [1] THEN ht_cv_branch `a:int64 = x` 2 THENL
   [ALL_TAC;X86_STEPS_TAC HT_SCOVER_EXEC [3]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CV_SEEK = prove
 (`!pc a b x y start rev.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scover_head /\ read RIP s = word(pc+8) /\
          ht_sc_cursors a b x y start rev s)
     (\s. read RIP s = word(pc + (if b = y then 35 else 13)) /\
          ht_sc_cursors a b x y start rev s)
     ht_cv_ro`,
  REWRITE_TAC[ht_cv_ro;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCOVER_EXEC [1] THEN ht_cv_branch `b:int64 = y` 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CV_TEST = prove
 (`!pc a b x y start rev r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scover_head /\ read RIP s = word(pc+18) /\
          ht_sc_cursors a b x y start rev s /\ read RAX s = r)
     (\s. if r = word 0
          then read RIP s = word(pc+8) /\ ht_sc_cursors a (word_add b (word 8)) x y start rev s
          else read RIP s = word pc /\ ht_sc_cursors (word_add a (word 8)) b x y start rev s)
     ht_cv_ro`,
  REWRITE_TAC[ht_cv_ro;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCOVER_EXEC [1] THEN ht_cv_branch `r:int64 = word 0` 2 THEN
  X86_STEPS_TAC HT_SCOVER_EXEC [3;4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_cv_call_frame = new_definition
 `ht_cv_call_frame stack = MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_CV_CALL = prove
 (`!pc stack. nonoverlapping (word pc,121) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scover_head /\ read RIP s = word(pc+13) /\
          read RSP s = stack)
     (\s. read RIP s = word(pc+44) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+18))
     (ht_cv_call_frame stack)`,
  REWRITE_TAC[ht_cv_call_frame] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCOVER_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_CV_RETURN = prove
 (`!pc stack ra ok x y start rev.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scover_head /\
          read RIP s = word(pc + (if ok then 38 else 35)) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read R11 s = x /\ read R14 s = y /\ read R15 s = start /\ read RBP s = rev)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read R11 s = x /\ read R14 s = y /\ read R15 s = start /\ read RBP s = rev /\
          read RAX s = if ok then word 1 else word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCOVER_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
