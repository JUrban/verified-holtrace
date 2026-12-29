(* Finish the candidate's type checks and set up the pair loop. *)
needs "../outer-proof/srange.ml";;
needs "../outer-proof/sbind_loop.ml";;
needs "../outer-proof/sets.ml";;

let ht_sopen_mc = define_assert_from_elf "ht_sopen_mc" "../sopen.o"
 ([0x49;0x8b;0x01;0x49;0x8b;0x04;0xc2;0x89;0xc0;0x48;0xff;0xc8;
   0x48;0xc1;0xe0;0x04;0x4c;0x8b;0x47;0x20;0x49;0x83;0x3c;0x00;
   0x00;0x74;0x03;0x31;0xc0;0xc3;0x48;0x8b;0x97;0x20;0x01;0x00;
   0x00;0x48;0x8b;0x8f;0x30;0x01;0x00;0x00;0x48;0xd1;0xe9;0x4d;
   0x89;0xd9;0x4c;0x89;0xd6;0x48;0x8b;0x7f;0x40]);;

let HT_SOPEN_EXEC = X86_MK_EXEC_RULE ht_sopen_mc;;

let ht_sopen_frame = new_definition
 `ht_sopen_frame = MAYCHANGE [RIP;RAX;RDX;RCX;RDI;RSI;R8;R9] ,,
                    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_sopen_spec =
 `!pc ctx slots cache wire tb p n y i w k.
    2*n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sopen_mc /\ read RIP s = word pc /\
          read RDI s = ctx /\ read R9 s = y /\ read R10 s = slots /\ read R11 s = cache /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
          read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*n) /\
          read (memory :> bytes64 y) s = i /\
          read (memory :> bytes64 (word_add slots (word(8*val i)))) s = w /\
          read (memory :> bytes64 (ht_key_addr tb (word_zx (word_zx w:int32)))) s = k)
     (\s. if k = word 0 then read RIP s = word(pc+57) /\
              read RDI s = wire /\ read RSI s = slots /\ read R9 s = cache /\
              read RDX s = p /\ read RCX s = word n
          else read RIP s = word(pc+27))
     ht_sopen_frame`;;

let HT_SOPEN = prove
 (ht_sopen_spec,
  REWRITE_TAC[ht_sopen_frame;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SOPEN_EXEC (1--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC `k:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SOPEN_EXEC [8] THENL [X86_STEPS_TAC HT_SOPEN_EXEC (9--14);ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_USHR;VAL_WORD;DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `2*n < 2 EXP 64 ==> n < 2 EXP 64`] THEN ARITH_TAC);;
let HT_SOPEN_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_sopen_mc /\ read RIP s = word(pc+27) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SOPEN_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
