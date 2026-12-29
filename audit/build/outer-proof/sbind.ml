(* Validate a named variable source, check its type and resolve both IDs. *)
needs "../outer-proof/ssite.ml";;
needs "../outer-proof/positions.ml";;

let ht_sbind_mc = define_assert_from_elf "ht_sbind_mc" "../sbind.o"
 ([0x49;0x89;0xd2;0x49;0x89;0xcb;0x45;0x31;0xc0;0x4d;0x85;0xdb;
   0x74;0x52;0x49;0x8b;0x02;0x4d;0x8b;0x72;0x08;0x48;0x8b;0x04;
   0xc6;0x4e;0x8b;0x34;0xf6;0x41;0x39;0xc6;0x75;0x3b;0x48;0xc1;
   0xe8;0x20;0x49;0xc1;0xee;0x20;0x49;0x89;0xc7;0x49;0xff;0xcf;
   0x49;0xc1;0xe7;0x04;0x4e;0x8b;0x3c;0x3f;0x49;0xc1;0xef;0x3e;
   0x4d;0x85;0xff;0x75;0x1c;0x41;0x0f;0xab;0xc0;0x41;0x8b;0x04;
   0x81;0x47;0x8b;0x34;0xb1;0x49;0x89;0x02;0x4d;0x89;0x72;0x08;
   0x49;0x83;0xc2;0x10;0x49;0xff;0xcb;0xeb;0xac;0x31;0xc0;0xc3]);;

let HT_SBIND_EXEC = X86_MK_EXEC_RULE ht_sbind_mc;;

let ht_sb_ro = new_definition
 `ht_sb_ro = MAYCHANGE [RIP;RAX;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_sb_read_spec =
 `!pc wire slots cache p n i j x y key.
    n < 2 EXP 64 - 1 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sbind_mc /\ read RIP s = word(pc+9) /\
          read RDI s = wire /\ read RSI s = slots /\ read R9 s = cache /\
          read R10 s = p /\ read R11 s = word(SUC n) /\
          read (memory :> bytes64 p) s = i /\
          read (memory :> bytes64 (word_add p (word 8))) s = j /\
          read (memory :> bytes64 (ht_cell slots (val i))) s = x /\
          read (memory :> bytes64 (ht_cell slots (val j))) s = y /\
          read (memory :> bytes64 (ht_key_addr wire (word_ushr x 32))) s = key)
     (\s. if (word_zx y:int32) = word_zx x /\ word_ushr key 62 = word 0
          then read RIP s = word(pc+65) /\ read RAX s = word_ushr x 32 /\
               read R14 s = word_ushr y 32
          else read RIP s = word(pc+93))
     ht_sb_ro`;;

let ht_sb_write_frame = new_definition
 `ht_sb_write_frame p =
    MAYCHANGE [RIP;RAX;R8;R10;R11;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 p;memory :> bytes64 (word_add p (word 8))]`;;

let ht_sb_write_spec =
 `!pc cache p n a b u v mask.
    nonoverlapping (word pc,96) (p,16) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_sbind_mc /\ read RIP s = word(pc+65) /\
          read R8 s = word_zx (mask:int32) /\ read R9 s = cache /\
          read R10 s = p /\ read R11 s = word(SUC n) /\ read RAX s = a /\ read R14 s = b /\
          read (memory :> bytes32 (word_add cache (word(4 * val a)))) s = u /\
          read (memory :> bytes32 (word_add cache (word(4 * val b)))) s = v)
     (\s. read RIP s = word(pc+9) /\ read R10 s = word_add p (word 16) /\ read R11 s = word n /\
          read R8 s = word_zx (word_or mask (word_shl (word 1) (val a MOD 32))) /\
          read (memory :> bytes64 p) s = word_zx u /\
          read (memory :> bytes64 (word_add p (word 8))) s = word_zx v)
     (ht_sb_write_frame p)`;;

let ht_sb_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SBIND_EXEC [n];;

let HT_SB_READ = prove
 (ht_sb_read_spec,
  REWRITE_TAC[ht_sb_ro;SOME_FLAGS;ht_cell;ht_key_addr] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(SUC n):int64) = SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SBIND_EXEC [1] THEN
  UNDISCH_THEN `val(word(SUC n):int64) = SUC n` (fun th ->
    RULE_ASSUM_TAC (REWRITE_RULE[th;NOT_SUC])) THEN
  X86_STEPS_TAC HT_SBIND_EXEC (2--7) THEN
  ht_sb_branch `(word_zx (y:int64):int32) = word_zx (x:int64)` 8 THENL
   [ALL_TAC;done_tac] THEN X86_STEPS_TAC HT_SBIND_EXEC (9--16) THEN
  ht_sb_branch `word_ushr (key:int64) 62 = word 0` 17 THEN done_tac);;

let HT_SB_WRITE = prove
 (ht_sb_write_spec,
  REWRITE_TAC[ht_sb_write_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SBIND_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[DIMINDEX_32;HT_MERGE_ZX;ADD1;
    WORD_RULE `word_sub (word(n+1)) (word 1):int64 = word n`] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN;DIMINDEX_32;ARITH_RULE `32 = 2 EXP 5`;MOD_MOD_EXP_MIN;
              ARITH_RULE `MIN (2 EXP 5) 5 = 5`]);;

let ht_sb_open_frame = new_definition
 `ht_sb_open_frame = MAYCHANGE [RIP;R8;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_SB_OPEN = prove
 (`!pc p n. ensures x86
     (\s. bytes_loaded s (word pc) ht_sbind_mc /\ read RIP s = word pc /\
          read RDX s = p /\ read RCX s = n)
     (\s. read RIP s = word(pc+9) /\ read R8 s = word 0 /\ read R10 s = p /\ read R11 s = n)
     ht_sb_open_frame`,
  REWRITE_TAC[ht_sb_open_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SBIND_EXEC (1--3) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SB_EMPTY = prove
 (`!pc bits. ensures x86
     (\s. bytes_loaded s (word pc) ht_sbind_mc /\ read RIP s = word(pc+9) /\
          read R11 s = word 0 /\ read R8 s = bits)
     (\s. read RIP s = word(pc+96) /\ read R8 s = bits)
     ht_sb_ro`,
  REWRITE_TAC[ht_sb_ro;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SBIND_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SB_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_sbind_mc /\ read RIP s = word(pc+93) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SBIND_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
