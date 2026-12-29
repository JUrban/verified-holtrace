(* Read and dispatch one named term. The work stack is separate from RSP. *)
needs "../outer-proof/binary.ml";;
needs "../outer-proof/rb_terms.ml";;

let ht_visit_mc = define_assert_from_elf "ht_visit_mc" "../visit.o"
 ([0x4c;0x8d;0xbc;0x24;0x00;0x00;0xd0;0xff;0x45;0x31;0xf6;0xbd;
   0x00;0x00;0x00;0x01;0x48;0x39;0xf1;0x74;0x77;0x48;0x8b;0x06;
   0x49;0x8b;0x04;0xc2;0x48;0xc1;0xe8;0x20;0x48;0x83;0xc6;0x08;
   0x48;0x85;0xed;0x74;0x60;0x48;0xff;0xcd;0x4c;0x39;0xd8;0x74;
   0x58;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;0x04;0x02;
   0x49;0x89;0xc0;0x49;0xc1;0xe8;0x3e;0x49;0x83;0xf8;0x02;0x72;
   0x32;0x49;0x89;0xc1;0x49;0xc1;0xe9;0x1f;0x41;0x81;0xe1;0xff;
   0xff;0xff;0x7f;0x25;0xff;0xff;0xff;0x7f;0x49;0x83;0xf8;0x02;
   0x74;0x07;0x4d;0x39;0xd9;0x74;0x14;0xeb;0xbb;0x49;0x81;0xfe;
   0x00;0x00;0x06;0x00;0x73;0x17;0x4f;0x89;0x0c;0xf7;0x49;0xff;
   0xc6;0xeb;0xa9;0x4d;0x85;0xf6;0x74;0x90;0x49;0xff;0xce;0x4b;
   0x8b;0x04;0xf7;0xeb;0x9b;0x31;0xc0;0xc3]);;

let HT_VISIT_EXEC = X86_MK_EXEC_RULE ht_visit_mc;;

let ht_visit_ro = new_definition
 `ht_visit_ro = MAYCHANGE [RIP;RAX;R8;R9;RBP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_visit_step_spec =
 `!pc mb i b k d fuel.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word(pc+36) /\
          read R11 s = b /\ read RDX s = mb /\ read RAX s = i /\
          read R14 s = d /\ read RBP s = fuel /\
          read (memory :> bytes64 (ht_key_addr mb i)) s = k)
     (\s. if fuel = word 0 \/ i = b then read RIP s = word(pc+137)
          else if val(word_ushr k 62) < 2 then read RIP s = word(pc+123)
          else if word_ushr k 62 = word 2 then
              if val d < 393216 then read RIP s = word(pc+114) /\
                read RAX s = ht_lo31 k /\ read R9 s = ht_hi31 k
              else read RIP s = word(pc+137)
          else if ht_hi31 k = b then read RIP s = word(pc+123)
          else read RIP s = word(pc+36) /\ read RAX s = ht_lo31 k)
     ht_visit_ro`;;

let ht_visit_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_VISIT_EXEC [n];;

let HT_VISIT_STEP = prove
 (ht_visit_step_spec,
  REWRITE_TAC[ht_visit_ro;SOME_FLAGS;ht_key_addr;ht_hi31;ht_lo31] THEN REPEAT GEN_TAC THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_VISIT_EXEC [1] THEN
  ht_visit_branch `fuel:int64 = word 0` 2 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_VISIT_EXEC [3;4] THEN
  ht_visit_branch `i:int64 = b` 5 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_VISIT_EXEC (6--11) THEN
  ht_visit_branch `val(word_ushr (k:int64) 62) < 2` 12 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_VISIT_EXEC (13--17) THEN
  ht_visit_branch `word_ushr (k:int64) 62 = word 2` 18 THENL
   [X86_STEPS_TAC HT_VISIT_EXEC [19] THEN
    ht_visit_branch `val (d:int64) < 393216` 20 THEN done_tac;
    X86_STEPS_TAC HT_VISIT_EXEC [19] THEN
    ht_visit_branch `word_zx (word_and (word_zx (word_ushr (k:int64) 31):int32) (word 2147483647)):int64 = b` 20 THENL
     [done_tac;X86_STEPS_TAC HT_VISIT_EXEC [21] THEN done_tac]]);;

let ht_visit_push_frame = new_definition
 `ht_visit_push_frame work d =
    MAYCHANGE [RIP;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (ht_cell work d)]`;;

let ht_visit_push_spec =
 `!pc work d v. d < 393216 /\ nonoverlapping (word pc,140) (ht_cell work d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word(pc+114) /\
          read R14 s = word d /\ read R15 s = work /\ read R9 s = v)
     (\s. read RIP s = word(pc+36) /\ read R14 s = word(SUC d) /\
          read (memory :> bytes64 (ht_cell work d)) s = v)
     (ht_visit_push_frame work d)`;;

let HT_VISIT_PUSH = prove
 (ht_visit_push_spec,
  REWRITE_TAC[ht_visit_push_frame;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_VISIT_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD]);;

let ht_visit_pop_frame = new_definition
 `ht_visit_pop_frame = MAYCHANGE [RIP;RAX;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_visit_pop_spec =
 `!pc work d v. d < 393216 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_visit_mc /\ read RIP s = word(pc+123) /\
          read R14 s = word(SUC d) /\ read R15 s = work /\
          read (memory :> bytes64 (ht_cell work d)) s = v)
     (\s. read RIP s = word(pc+36) /\ read R14 s = word d /\ read RAX s = v)
     ht_visit_pop_frame`;;

let HT_VISIT_POP = prove
 (ht_visit_pop_spec,
  REWRITE_TAC[ht_visit_pop_frame;SOME_FLAGS;ht_cell] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ ~(word(SUC d):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `d < 393216 ==> d < 2 EXP 64 /\ SUC d < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_VISIT_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN X86_STEPS_TAC HT_VISIT_EXEC [2] THEN
  X86_STEPS_TAC HT_VISIT_EXEC [3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(d+1)) (word 1):int64 = word d`]) THEN
  X86_STEPS_TAC HT_VISIT_EXEC [4;5] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
