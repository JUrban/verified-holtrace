(* The name check reads exactly the name and size fields of each
   descriptor. Entry preserves all three driver arguments. *)
needs "../../proof/outer_pins.ml";;
needs "../outer-proof/opaque_name.ml";;

let ht_manifest_mc = define_assert_from_elf "ht_manifest_mc" "../manifest.o"
  [0x4c;0x8b;0x82;0x78;0x01;0x00;0x00;0x4c;0x8b;0x8a;0x80;0x01;
   0x00;0x00;0x4d;0x85;0xc9;0x74;0x5f;0x49;0x8b;0x00;0x49;0x8b;
   0x68;0x08;0x48;0x85;0xed;0x74;0x47;0x48;0x83;0xfd;0x01;0x75;
   0x10;0x48;0x0f;0xb6;0x08;0x48;0x83;0xf9;0x3d;0x74;0x37;0x48;
   0x83;0xf9;0x40;0x74;0x31;0x49;0x83;0xc0;0x30;0x49;0xff;0xc9;
   0x4d;0x89;0xc2;0x4d;0x89;0xcb;0x4d;0x85;0xdb;0x74;0xc7;0x49;
   0x39;0x6a;0x08;0x75;0x1c;0x4d;0x8b;0x32;0x48;0x89;0xe9;0x48;
   0xff;0xc9;0x4c;0x0f;0xb6;0x3c;0x08;0x45;0x3a;0x3c;0x0e;0x75;
   0x08;0x48;0x85;0xc9;0x75;0xed;0x31;0xc0;0xc3;0x49;0x83;0xc2;
   0x30;0x49;0xff;0xcb;0xeb;0xd0];;

let HT_MF_EXEC = X86_MK_EXEC_RULE ht_manifest_mc;;

let ht_mf_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_MF_EXEC [n];;

let ht_mf_fixed = new_definition
 `ht_mf_fixed s t <=>
    read memory t = read memory s /\ read RSP t = read RSP s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\ read RDX t = read RDX s /\
    ht_claim_regs s t`;;

let ht_mf_outer = new_definition
 `ht_mf_outer s t <=>
    ht_mf_fixed s t /\ read R8 t = read R8 s /\ read R9 t = read R9 s /\
    read RAX t = read RAX s /\ read RBP t = read RBP s`;;

let ht_mf_inner = new_definition
 `ht_mf_inner s t <=>
    ht_mf_outer s t /\ read R10 t = read R10 s /\ read R11 t = read R11 s`;;

let ht_mf_scan = new_definition
 `ht_mf_scan = MAYCHANGE [RIP;RCX;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_MF_SCAN = prove
 (`!s t. ht_mf_scan s t ==> ht_mf_inner s t /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_mf_scan;ht_mf_inner;ht_mf_outer;ht_mf_fixed;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_mf_char_spec =
 `!pc a b x y n. n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_manifest_mc /\
          read RIP s = word(pc+83) /\ read RAX s = a /\ read R14 s = b /\ read RCX s = word(SUC n) /\
          read (memory :> bytes8 (word_add a (word (1 * val (word n:int64))))) s = x /\
          read (memory :> bytes8 (word_add b (word (1 * val (word n:int64))))) s = y)
     (\s. if x = y then
             read RIP s = word(pc + (if n = 0 then 102 else 83)) /\ read RCX s = word n
          else read RIP s = word(pc+105))
     ht_mf_scan`;;

let HT_MF_CHAR = prove
 (ht_mf_char_spec,
  REWRITE_TAC[ht_mf_scan;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(word n:int64 = word 0) <=> n = 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_LT;VAL_WORD_0];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MF_EXEC [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `SUC n = n+1`;WORD_SUB_ADD]) THEN
  X86_STEPS_TAC HT_MF_EXEC [2;3] THEN RULE_ASSUM_TAC(REWRITE_RULE[HT_ON_BYTE]) THEN
  ht_mf_branch `(x:byte) = y` 4 THENL
   [X86_STEPS_TAC HT_MF_EXEC [5] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `(word n:int64 = word 0) <=> n = 0`]) THEN
    ht_mf_branch `n = 0` 6;ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
