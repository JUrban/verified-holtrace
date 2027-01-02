(* Hypothesis insertion and union. The scan starts at the most recent entry. *)
needs "../../proof/bin_basic.ml";;

let ht_bin_collect_mc = define_assert_from_elf "ht_bin_collect_mc" "../bin_collect.o"
 [0x48;0x89;0xf0;0x48;0x85;0xc9;0x74;0x0a;0x44;0x8b;0x02;0x48;
  0x83;0xc2;0x04;0x48;0xff;0xc9;0x49;0x89;0xc1;0x4d;0x85;0xc9;
  0x74;0x0e;0x49;0xff;0xc9;0x46;0x39;0x04;0x8f;0x74;0x14;0x4d;
  0x85;0xc9;0x75;0xf2;0x48;0x3d;0x00;0x00;0x01;0x00;0x73;0x0d;
  0x44;0x89;0x04;0x87;0x48;0xff;0xc0;0x48;0x85;0xc9;0x75;0xcc;
  0xc3;0x31;0xc0;0xc3];;

let HT_BIN_COLLECT_EXEC = X86_MK_EXEC_RULE ht_bin_collect_mc;;

let ht_hc_scan_regs = new_definition
 `ht_hc_scan_regs = MAYCHANGE [RIP;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_hc_start =
  REWRITE_TAC[fst HT_BIN_COLLECT_EXEC;C_ARGUMENTS;ht_hc_scan_regs;ht_seek_stack;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;
let ht_hc_steps l = X86_STEPS_TAC HT_BIN_COLLECT_EXEC l;;
let ht_hc_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC (WORD_ZX_0::ht_seek_rules);;

let HT_HC_START = prove
 (`!pc work n ptr m item.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word pc /\
          C_ARGUMENTS [work;n;ptr;m;item] s)
     (\t. read RDI t = work /\ read RAX t = n /\ read RDX t = ptr /\ read RCX t = m /\
          read R8 t = item /\ read RIP t = (if m = word 0 then word(pc+18) else word(pc+8)))
     (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_hc_start THEN ht_hc_steps [1;2;3] THEN ht_seek_split `m:int64 = word 0` THEN ht_hc_finish);;

let HT_HC_LOAD = prove
 (`!pc ptr m x.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+8) /\
          read RDX s = ptr /\ read RCX s = word_add m (word 1) /\
          read (memory :> bytes32 ptr) s = x)
     (\t. read RIP t = word(pc+18) /\ read R8 t = word_zx x /\
          read RDX t = word_add ptr (word 4) /\ read RCX t = m)
     (MAYCHANGE [RIP;R8;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_hc_start THEN ht_hc_steps [1;2;3] THEN ht_hc_finish);;

let HT_HC_VISIT = prove
 (`!pc n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+18) /\ read RAX s = n)
     (\t. read R9 t = n /\ read RIP t = (if n = word 0 then word(pc+40) else word(pc+26)))
     ht_hc_scan_regs`,
  ht_hc_start THEN ht_hc_steps [1;2;3] THEN ht_seek_split `n:int64 = word 0` THEN ht_hc_finish);;

let HT_HC_SCAN_ONE = prove
 (`!pc work k x (item:int32).
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+26) /\
          read RDI s = work /\ read R9 s = word_add k (word 1) /\ read R8 s = word_zx item /\
          read (memory :> bytes32 (ht_seek_stack work k)) s = x)
     (\t. read R9 t = k /\ read RIP t =
          (if item = x then word(pc+55) else if k = word 0 then word(pc+40) else word(pc+26)))
     ht_hc_scan_regs`,
  ht_hc_start THEN ht_hc_steps [1] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_hc_steps [2;3] THEN ht_seek_split `(item:int32) = x` THENL
   [ht_hc_finish;ht_hc_steps [4;5] THEN ht_seek_split `k:int64 = word 0` THEN ht_hc_finish]);;

let HT_HC_CMP = prove
 (`!x:int64. (&(val x) - &65536:int = &(val(word_sub x (word 65536))) <=> ~(val x < 65536))`,
  GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;DIMINDEX_64;VAL_WORD;GSYM INT_OF_NUM_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;

let HT_HC_FULL = prove
 (`!pc k.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+40) /\ read RAX s = k)
     (\t. read RIP t = (if val k < 65536 then word(pc+48) else word(pc+61)))
     ht_hc_scan_regs`,
  ht_hc_start THEN ht_hc_steps [1;2] THEN RULE_ASSUM_TAC (REWRITE_RULE[HT_HC_CMP]) THEN
  ht_seek_split `val (k:int64) < 65536` THEN ht_hc_finish);;

let HT_HC_APPEND = prove
 (`!pc work k (item:int32).
    nonoverlapping (word pc,LENGTH ht_bin_collect_mc) (ht_seek_stack work k,4)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+48) /\
          read RDI s = work /\ read RAX s = k /\ read R8 s = word_zx item)
     (\t. read RIP t = word(pc+55) /\ read RAX t = word_add k (word 1) /\
          read (memory :> bytes32 (ht_seek_stack work k)) t = item)
     (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32 (ht_seek_stack work k)])`,
  ht_hc_start THEN ht_hc_steps [1;2] THEN ht_hc_finish);;

let HT_HC_NEXT = prove
 (`!pc m.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+55) /\ read RCX s = m)
     (\t. read RIP t = (if m = word 0 then word(pc+60) else word(pc+8)))
     ht_hc_scan_regs`,
  ht_hc_start THEN ht_hc_steps [1;2] THEN ht_seek_split `m:int64 = word 0` THEN ht_hc_finish);;

let HT_HC_FINISH = prove
 (`!pc stack ra ok n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_collect_mc /\ read RIP s = word(pc+(if ok then 60 else 61)) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = n)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          read RAX t = (if ok then n else word 0))
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ht_hc_start THENL
   [ht_hc_steps [1];ht_hc_steps [1;2]] THEN ht_hc_finish);;
