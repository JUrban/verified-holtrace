(* Read an explicit substitution pair. A bad ID cannot reach a node load. *)
needs "../../proof/bin_begin.ml";;

let ht_bin_pair_mc = define_assert_from_elf "ht_bin_pair_mc" "../bin_pair.o"
 [0x4c;0x89;0xc8;0x48;0xc1;0xe8;0x20;0x85;0xc9;0x0f;0x84;0x8c;
  0x00;0x00;0x00;0x45;0x89;0xca;0x81;0xf9;0x00;0x00;0x40;0x00;
  0x44;0x0f;0x43;0xd0;0x44;0x39;0xd1;0x73;0x7a;0x45;0x85;0xc0;
  0x74;0x75;0x41;0x81;0xf8;0x00;0x00;0x40;0x00;0x41;0x0f;0x42;
  0xc1;0x41;0x39;0xc0;0x73;0x65;0x49;0x89;0xca;0x49;0xc1;0xe2;
  0x04;0x42;0x8b;0x04;0x17;0xc1;0xe8;0x1d;0x83;0xf8;0x01;0x75;
  0x52;0x8b;0x04;0x8e;0x42;0x3b;0x04;0x86;0x75;0x49;0x44;0x8b;
  0x5a;0x1c;0x41;0x81;0xfb;0x00;0x00;0x01;0x00;0x73;0x3c;0x4a;
  0x8b;0x44;0x17;0x08;0x48;0x09;0x02;0x42;0x89;0x8c;0x9a;0x40;
  0x00;0x01;0x00;0x41;0xff;0xc3;0x44;0x89;0x5a;0x1c;0x8b;0x42;
  0x18;0x89;0x84;0xca;0x40;0x00;0x05;0x00;0x44;0x89;0x84;0xca;
  0x44;0x00;0x05;0x00;0x49;0xc1;0xe0;0x04;0x4a;0x8b;0x44;0x07;
  0x08;0x48;0x09;0x42;0x08;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;
  0xc0;0xc3];;

let HT_BIN_PAIR_EXEC = X86_MK_EXEC_RULE ht_bin_pair_mc;;

let ht_bp_live = new_definition
 `ht_bp_live (n:int32) (p:int32) (i:int32) <=>
     ~(i = word 0) /\ val i < val(if val i < 4194304 then n else p)`;;

let HT_BP_LIVE = prove
 (`!n p i. ht_bp_live n p i ==> ht_bin_live 1 (val n) (val p) i`,
  REWRITE_TAC[ht_bp_live;ht_bin_live;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let ht_bp_start =
  REWRITE_TAC[fst HT_BIN_PAIR_EXEC;HT_BIN_SLOT_RAW;HT_BIN_INDEX_RAW;ht_match_regs;
              HT_MM_SLOT;HT_MM_LIST;ADD_CLAUSES;ARITH_RULE `327744 + 4 = 327748`;
              C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_bp_steps l = X86_STEPS_TAC HT_BIN_PAIR_EXEC l;;
let ht_bp_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC (ht_bp_live::ht_seek_rules);;
let ht_bp_check i j cond =
  ht_bp_steps (i--j) THEN (let bad = ht_bp_steps [j+1;j+2] THEN ht_bp_finish in
   if is_neg cond then ht_seek_split (dest_neg cond) THENL [bad;ALL_TAC]
   else ht_seek_split cond THENL [ALL_TAC;bad]);;

let HT_BP_TEST = prove
 (`!pc stack ra nodes nt ctx i j n p u tx ty k.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_pair_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;word_join p n] s /\
          read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = u /\
          read (memory :> bytes32 (ht_bin_index nt i)) s = tx /\
          read (memory :> bytes32 (ht_bin_index nt j)) s = ty /\
          read (memory :> bytes32 (word_add ctx (word 28))) s = k)
     (\t. if ht_bp_live n p i /\ ht_bp_live n p j /\ word_ushr u 29 = word 1 /\
             tx = ty /\ val k < 65536 then
            read RIP t = word(pc+95) /\ read RSP t = stack /\
            read RDI t = nodes /\ read RDX t = ctx /\ read RCX t = word_zx i /\
            read R8 t = word_zx j /\ read R10 t = word_shl (word_zx i) 4 /\
            read R11 t = word_zx k
          else read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ read RAX t = word 0)
     (MAYCHANGE [RIP;RSP;RAX;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_bp_start THEN ht_bp_check 1 4 `~((i:int32) = word 0)` THEN
  ht_bp_check 5 9 `val(i:int32) < val(if val i < 4194304 then n:int32 else p)` THEN
  ht_bp_check 10 11 `~((j:int32) = word 0)` THEN
  ht_bp_check 12 15 `val(j:int32) < val(if val j < 4194304 then n:int32 else p)` THEN
  ht_bp_check 16 21 `word_ushr (u:int32) 29 = word 1` THEN
  ht_bp_check 22 24 `(tx:int32) = ty` THEN
  ht_bp_steps (25--27) THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_mm_cmp 65536]) THEN
  ht_seek_split `val(k:int32) < 65536` THENL [ALL_TAC;ht_bp_steps [28;29]] THEN ht_bp_finish);;

let HT_BP_TEST_KEEP = ht_bin_preserve_rule HT_BP_TEST `[]:(int64#num)list`;;
