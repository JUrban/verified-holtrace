(* Conclusion plus two set inclusions. Empty ranges tail-call the comparison. *)
needs "../outer-proof/scover_run.ml";;
needs "../outer-proof/sbind_loop.ml";;

let ht_sclaim_mc = define_assert_from_elf "ht_sclaim_mc" "../sclaim.o"
 ([0x31;0xed;0x4d;0x39;0xd9;0x75;0x07;0x4d;0x39;0xf2;0x75;0x3d;
   0xeb;0x6a;0x41;0x51;0x4d;0x89;0xd7;0x4d;0x89;0xd9;0x4d;0x89;
   0xf2;0xe8;0x5a;0x00;0x00;0x00;0x41;0x59;0x48;0x85;0xc0;0x74;
   0x24;0x41;0x51;0xe8;0x20;0x00;0x00;0x00;0x41;0x5a;0x48;0x85;
   0xc0;0x74;0x16;0x4d;0x89;0xf9;0x4d;0x89;0xd7;0x4c;0x89;0xd8;
   0x4d;0x89;0xf3;0x49;0x89;0xc6;0xbd;0x01;0x00;0x00;0x00;0xeb;
   0x03;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_scover_mc))));;

let ht_sclaim_head = define_word_list "ht_sclaim_head"
  (mk_list(fst(chop_list 197 (dest_list(rhs(concl ht_sclaim_mc)))),`:byte`));;

let HT_SCLAIM_EXEC = X86_MK_EXEC_RULE ht_sclaim_head;;

let ht_sl_regs = new_definition
 `ht_sl_regs a b x y s <=> read R9 s = a /\ read R10 s = b /\ read R11 s = x /\ read R14 s = y`;;

let ht_sl_ro = new_definition
 `ht_sl_ro = MAYCHANGE [RIP;RSP;RAX;R9;R10;R11;R14;R15;RBP] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_sl_push = new_definition
 `ht_sl_push stack = ht_sl_ro ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16))]`;;

let ht_sl_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SCLAIM_EXEC [n];;

let ht_sl_open_spec =
 `!pc stack a b x y.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sclaim_head /\ read RIP s = word pc /\
          read RSP s = stack /\ ht_sl_regs a b x y s)
     (\s. read RIP s = word(pc + (if a = x then if b = y then 120 else 73 else 14)) /\
          read RSP s = stack /\ ht_sl_regs a b x y s /\ read RBP s = word 0)
     ht_sl_ro`;;

let ht_sl_conclusion_spec =
 `!pc stack a b x y.
    nonoverlapping (word pc,197) (word_sub stack (word 16),16) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sclaim_head /\ read RIP s = word(pc+14) /\
          read RSP s = stack /\ ht_sl_regs a b x y s /\ read RBP s = word 0)
     (\s. read RIP s = word(pc+120) /\ read RSP s = word_sub stack (word 16) /\
          ht_sc_cursors x y x y b (word 0) s /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = a /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+30))
     (ht_sl_push stack)`;;

let ht_sl_back_spec =
 `!pc stack a b x y r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sclaim_head /\ read RIP s = word(pc+30) /\
          read RSP s = word_sub stack (word 8) /\ ht_sc_cursors x y x y b (word 0) s /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = a /\ read RAX s = r)
     (\s. read RIP s = word(pc + (if r = word 0 then 73 else 37)) /\
          read RSP s = stack /\ ht_sc_cursors a y x y b (word 0) s)
     ht_sl_ro`;;

let ht_sl_subset_spec =
 `!pc stack a b x y.
    nonoverlapping (word pc,197) (word_sub stack (word 16),16) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sclaim_head /\ read RIP s = word(pc+37) /\
          read RSP s = stack /\ ht_sc_cursors a y x y b (word 0) s)
     (\s. read RIP s = word(pc+76) /\ read RSP s = word_sub stack (word 16) /\
          ht_sc_cursors a y x y b (word 0) s /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = a /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = word(pc+44))
     (ht_sl_push stack)`;;

let ht_sl_swap_spec =
 `!pc stack a b x y r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sclaim_head /\ read RIP s = word(pc+44) /\
          read RSP s = word_sub stack (word 8) /\ read R11 s = x /\ read R14 s = y /\
          read R15 s = b /\ read RBP s = word 0 /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = a /\ read RAX s = r)
     (\s. read RSP s = stack /\
          (if r = word 0 then read RIP s = word(pc+73) else
             read RIP s = word(pc+76) /\ ht_sc_cursors b a y x a (word 1) s))
     ht_sl_ro`;;

let HT_SL_OPEN = prove
 (ht_sl_open_spec,
  REWRITE_TAC[ht_sl_ro;ht_sl_regs;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCLAIM_EXEC [1;2] THEN ht_sl_branch `a:int64 = x` 3 THENL
   [X86_STEPS_TAC HT_SCLAIM_EXEC [4] THEN ht_sl_branch `b:int64 = y` 5 THENL
     [X86_STEPS_TAC HT_SCLAIM_EXEC [6];ALL_TAC];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SL_CONCLUSION = prove
 (ht_sl_conclusion_spec,
  REWRITE_TAC[ht_sl_push;ht_sl_ro;ht_sl_regs;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCLAIM_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_sc_adjust) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_SL_BACK = prove
 (ht_sl_back_spec,
  REWRITE_TAC[ht_sl_ro;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCLAIM_EXEC [1;2] THEN ht_sl_branch `r:int64 = word 0` 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ht_sc_adjust);;

let HT_SL_SUBSET = prove
 (ht_sl_subset_spec,
  REWRITE_TAC[ht_sl_push;ht_sl_ro;ht_sl_regs;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCLAIM_EXEC (1--2) THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_sc_adjust) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_SL_SWAP = prove
 (ht_sl_swap_spec,
  REWRITE_TAC[ht_sl_ro;ht_sc_cursors;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCLAIM_EXEC [1;2] THEN ht_sl_branch `r:int64 = word 0` 3 THENL
   [ALL_TAC;X86_STEPS_TAC HT_SCLAIM_EXEC (4--10)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ht_sc_adjust);;

let HT_SL_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_sclaim_head /\ read RIP s = word(pc+73) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCLAIM_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
