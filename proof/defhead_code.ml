(* The equality decoder supplies two operand IDs. Test the left term's
   tag before using it as a variable. No memory writes. *)
needs "../outer-proof/equation.ml";;
needs "../../proof/manifest_return.ml";;
needs "../../proof/seal_return.ml";;

let ht_defhead_mc = define_assert_from_elf "ht_defhead_mc" "../defhead.o"
  [0x49;0xff;0xc8;0x49;0xc1;0xe0;0x04;0x4a;0x8b;0x04;0x02;0x49;
   0x89;0xc2;0x49;0xc1;0xea;0x3e;0x75;0x48;0x89;0xc5;0x81;0xe5;
   0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;0x48;0xff;0xc8;0x48;
   0xc1;0xe0;0x04;0x48;0x8b;0x04;0x07;0x44;0x38;0xd8;0x75;0x2c;
   0x48;0xc1;0xe8;0x08;0x49;0x89;0xc6;0x48;0x85;0xc9;0x74;0x23;
   0x48;0x85;0xc0;0x74;0x1b;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;
   0x48;0x8b;0x04;0x07;0x3a;0x06;0x75;0x0c;0x48;0xc1;0xe8;0x08;
   0x48;0xff;0xc6;0x48;0xff;0xc9;0xeb;0xdb;0x31;0xc0;0xc3;0x48;
   0x85;0xc0;0x75;0xf8;0x4d;0x89;0xc8;0x48;0x89;0xe9;0xb8;0x01;
   0x00;0x00;0x00;0xc3];;

let HT_DH_EXEC = X86_MK_EXEC_RULE ht_defhead_mc;;

let ht_dh_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_DH_EXEC [n];;

let ht_dh_base = new_definition
 `ht_dh_base s t <=>
    read memory t = read memory s /\ read RSP t = read RSP s /\
    read RDI t = read RDI s /\ read R9 t = read R9 s /\ ht_claim_regs s t`;;

let ht_dh_tag = new_definition
 `ht_dh_tag = MAYCHANGE [RIP;R8;R10;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_DH_TAG_KEEP = prove
 (`!s t. ht_dh_tag s t ==>
    ht_dh_base s t /\ read R11 t = read R11 s /\ read RCX t = read RCX s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_dh_tag;ht_dh_base;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_DH_TAG = prove
 (`!pc mb i x. ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word pc /\
          read R8 s = i /\ read RDX s = mb /\ read (memory :> bytes64 (ht_key_addr mb i)) s = x)
     (\s. if word_ushr x 62 = word 0 then read RIP s = word(pc+20) /\ read RAX s = x
          else read RIP s = word(pc+92)) ht_dh_tag`,
  REWRITE_TAC[ht_dh_tag;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DH_EXEC (1--5) THEN
  ht_dh_branch `word_ushr (x:int64) 62 = word 0` 6 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_dh_prefix = new_definition
 `ht_dh_prefix = MAYCHANGE [RIP;RAX;RBP;R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_DH_PREFIX_KEEP = prove
 (`!s t. ht_dh_prefix s t ==>
    ht_dh_base s t /\ read RCX t = read RCX s /\ read RSI t = read RSI s`,
  REWRITE_TAC[ht_dh_prefix;ht_dh_base;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_dh_prefix_spec =
 `!pc nb x w k. ensures x86
     (\s. bytes_loaded s (word pc) ht_defhead_mc /\ read RIP s = word(pc+20) /\
          read RAX s = x /\ read RDI s = nb /\ read R11 s = k /\
          read (memory :> bytes64 (ht_key_addr nb (word_ushr x 31))) s = w)
     (\s. if word_zx w:byte = word_zx k then
            read RIP s = word(pc+55) /\ read RBP s = ht_lo31 x /\
            read RAX s = word_ushr w 8 /\ read R14 s = word_ushr w 8
          else read RIP s = word(pc+92)) ht_dh_prefix`;;

let HT_DH_BYTE = prove
 (`!w:int64. word(val w MOD 256):byte = word_zx w`,
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;VAL_WORD_ZX_GEN;DIMINDEX_64;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let HT_DH_PREFIX = prove
 (ht_dh_prefix_spec,
  REWRITE_TAC[ht_dh_prefix;SOME_FLAGS;ht_key_addr;ht_lo31] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DH_EXEC (1--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_DH_BYTE]) THEN
  ht_dh_branch `word_zx (w:int64):byte = word_zx (k:int64)` 8 THENL
   [X86_STEPS_TAC HT_DH_EXEC [9;10];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;
