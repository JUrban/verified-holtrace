(* The two one-byte variable names are data in the text section.
   Decode the prefix and use the exact linked law checker as a tail. *)
needs "../../proof/bijlaw.ml";;

let ht_bijclaim_mc = define_assert_from_elf "ht_bijclaim_mc" "../bijclaim.o"
 ([0x48;0x8b;0x53;0x40;0x48;0x85;0xc9;0x75;0x10;0x4d;0x8d;0x7e;
    0x20;0x4c;0x8d;0x1d;0xd6;0x00;0x00;0x00;0xe9;0xd3;0x00;0x00;
    0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_equation_mc)))
  @ [0x49;0xff;0xc8;0x49;0xc1;0xe0;0x04;0x4a;0x8b;0x04;0x02;0x49;
    0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;0x02;0x75;0x3f;
    0x89;0xc1;0x81;0xe1;0xff;0xff;0xff;0x7f;0x74;0x35;0x48;0xc1;
    0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;0x49;0x8b;0x7e;0x10;0x48;
    0x8b;0x73;0x78;0x48;0x8b;0x34;0xfe;0x48;0xc1;0xee;0x20;0x48;
    0x39;0xf0;0x75;0x17;0x4c;0x89;0xc8;0x48;0xc1;0xe0;0x20;0x4d;
    0x89;0xf7;0x49;0x83;0xc6;0x20;0x4c;0x8d;0x1d;0x06;0x00;0x00;
    0x00;0xeb;0x05;0x31;0xc0;0xc3;0x61;0x72]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijlaw_mc))));;

let ht_bj_code =
  let bs = fst(chop_list 234 (dest_list(rhs(concl ht_bijclaim_mc)))) in
  new_definition (mk_eq(`ht_bj_code:byte list`,mk_list(bs,`:byte`)));;

let HT_BJ_EXEC = X86_MK_EXEC_RULE ht_bj_code;;
let HT_BJ_CODE = REWRITE_RULE[ADD_CLAUSES] (BYTES_LOADED_SUBPROGRAM_RULE ht_bijclaim_mc ht_bj_code 0);;
let HT_BJ_EQ = BYTES_LOADED_SUBPROGRAM_RULE ht_bijclaim_mc ht_equation_mc 25;;
let HT_BJ_LAW = BYTES_LOADED_SUBPROGRAM_RULE ht_bijclaim_mc ht_bijlaw_mc 236;;
let HT_BJ_A = BYTES_LOADED_SUBPROGRAM_RULE ht_bijclaim_mc (REFL `[word 97:byte]`) 234;;
let HT_BJ_R = BYTES_LOADED_SUBPROGRAM_RULE ht_bijclaim_mc (REFL `[word 114:byte]`) 235;;

let ht_bj_open = new_definition
 `ht_bj_open = MAYCHANGE [RIP;RDX;R15;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_bj_pred = new_definition
 `ht_bj_pred = MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RCX;R8;R10;R11;R14;R15] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_BJ_OPEN_KEEP = prove
 (`!s t. ht_bj_open s t ==> ht_dh_post s t /\ read RSP t = read RSP s /\
    read R14 t = read R14 s /\ read RAX t = read RAX s /\ read RCX t = read RCX s`,
  REWRITE_TAC[ht_bj_open;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_BJ_PRED_KEEP = prove
 (`!s t. ht_bj_pred s t ==> ht_dh_post s t /\ read RDX t = read RDX s`,
  REWRITE_TAC[ht_bj_pred;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_BJ_OPEN = prove
 (`!pc ctx mb q rep. ensures x86
     (\s. bytes_loaded s (word pc) ht_bj_code /\ read RIP s = word pc /\
          read RBX s = ctx /\ read R14 s = q /\ read RCX s = (if rep then word 1 else word 0) /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb)
     (\s. read RDX s = mb /\
          (if rep then read RIP s = word(pc+25)
           else read RIP s = word(pc+236) /\ read R15 s = word_add q (word 32) /\
                read R11 s = word(pc+234)))
     ht_bj_open`,
  REWRITE_TAC[ht_bj_open;SOME_FLAGS] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `rep:bool` THEN
  REWRITE_TAC[] THENL [X86_SIM_TAC HT_BJ_EXEC (1--3);X86_SIM_TAC HT_BJ_EXEC (1--6)] THEN
  CONV_TAC WORD_RULE);;

let ht_bj_pred_spec =
 `!pc stack ra ctx mb q i j key slot slots pred.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bj_code /\ read RIP s = word(pc+144) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R14 s = q /\ read RDX s = mb /\ read R8 s = i /\ read R9 s = j /\
          read (memory :> bytes64 (ht_key_addr mb i)) s = key /\
          read (memory :> bytes64 (word_add q (word 16))) s = slot /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add slots (word(8*val slot)))) s = pred)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc+236) /\ read RSP s = stack /\
          read R14 s = word_add q (word 32) /\ read R15 s = q /\ read R11 s = word(pc+235) /\
          read RAX s = word_shl j 32 /\ read RCX s = ht_lo31 key /\
          word_ushr key 62 = word 2 /\ ~(ht_lo31 key = word 0) /\ ht_hi31 key = word_ushr pred 32)
     ht_bj_pred`;;

let ht_bj_test i cond =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_GOAL_ZX]) THEN
  ASM_CASES_TAC cond THEN
  FIRST_X_ASSUM (fun h -> let th = REWRITE_RULE[TAUT `(~ ~p) <=> p`] h in
    RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_BJ_EXEC [i] THENL
   [ALL_TAC; X86_STEPS_TAC HT_BJ_EXEC [i+1;i+2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

let HT_BJ_ZX = prove
 (`!x:int32. (word_zx x:int64 = word 0) <=> x = word 0`,
  SIMP_TAC[GSYM VAL_EQ_0;VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH]);;

let HT_BJ_PRED = prove
 (ht_bj_pred_spec,
  REWRITE_TAC[ht_bj_pred;SOME_FLAGS;ht_key_addr;ht_hi31;ht_lo31] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BJ_EXEC (1--6) THEN
  ht_bj_test 7 `word_ushr (key:int64) 62 = word 2` THEN
  X86_STEPS_TAC HT_BJ_EXEC [8;9] THEN
  ht_bj_test 10 `~(word_and (word_zx (key:int64):int32) (word 2147483647) = word 0)` THEN
  X86_STEPS_TAC HT_BJ_EXEC (11--17) THEN
  ht_bj_test 18 `word_zx (word_and (word_zx (word_ushr (key:int64) 31):int32) (word 2147483647)) =
                  word_ushr (pred:int64) 32` THEN
  X86_STEPS_TAC HT_BJ_EXEC (19--24) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[HT_GOAL_ZX] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[HT_BJ_ZX] THEN CONV_TAC WORD_RULE);;
