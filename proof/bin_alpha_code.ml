(* Instruction blocks for comparing a pair of terms. The work index
   counts eight-byte words. Each stack entry occupies two words. *)
needs "../../proof/bin_abs.ml";;

let ht_bin_alpha_mc = define_assert_from_elf "ht_bin_alpha_mc" "../bin_alpha.o"
 [0x45;0x31;0xc9;0x45;0x31;0xd2;0x89;0xd0;0x48;0xc1;0xe0;0x04;
  0x39;0xd1;0x75;0x0b;0x4c;0x85;0x54;0x07;0x08;0x0f;0x84;0xf1;
  0x00;0x00;0x00;0x44;0x8b;0x1c;0x07;0x41;0x81;0xfb;0x00;0x00;
  0x00;0x60;0x0f;0x82;0xab;0x00;0x00;0x00;0x49;0x81;0xf9;0x00;
  0x00;0x00;0x10;0x0f;0x83;0xc3;0x00;0x00;0x00;0x48;0xc1;0xe1;
  0x04;0x8b;0x14;0x0f;0x45;0x85;0xdb;0x78;0x3c;0x81;0xfa;0x00;
  0x00;0x00;0x60;0x0f;0x82;0xab;0x00;0x00;0x00;0x85;0xd2;0x0f;
  0x88;0xa3;0x00;0x00;0x00;0x8b;0x44;0x07;0x04;0x43;0x89;0x04;
  0xc8;0x8b;0x44;0x0f;0x04;0x43;0x89;0x44;0xc8;0x04;0x89;0xd1;
  0x81;0xe1;0xff;0xff;0xff;0x07;0x44;0x89;0xda;0x81;0xe2;0xff;
  0xff;0xff;0x07;0x49;0x83;0xc1;0x02;0xeb;0x85;0x85;0xd2;0x79;
  0x77;0x47;0x89;0x1c;0xc8;0x43;0x89;0x54;0xc8;0x04;0x4f;0x89;
  0x54;0xc8;0x08;0x41;0x81;0xe3;0xff;0xff;0xff;0x07;0x81;0xe2;
  0xff;0xff;0xff;0x07;0x46;0x8b;0x14;0x9e;0x44;0x3b;0x14;0x96;
  0x75;0x52;0x4f;0x8b;0x54;0xc8;0x08;0x44;0x39;0xda;0x74;0x12;
  0x49;0xc1;0xe3;0x04;0x48;0xc1;0xe2;0x04;0x4e;0x0b;0x54;0x1f;
  0x08;0x4c;0x0b;0x54;0x17;0x08;0x8b;0x54;0x07;0x04;0x8b;0x4c;
  0x0f;0x04;0x49;0x83;0xc1;0x02;0xe9;0x2f;0xff;0xff;0xff;0x81;
  0xca;0x00;0x00;0x00;0x80;0x81;0xc9;0x00;0x00;0x00;0x80;0x4c;
  0x89;0xc8;0x48;0x85;0xc0;0x74;0x14;0x48;0x83;0xe8;0x02;0x41;
  0x39;0x14;0xc0;0x74;0x10;0x41;0x39;0x4c;0xc0;0x04;0x75;0xea;
  0x31;0xc0;0xc3;0x39;0xd1;0x75;0xf9;0xeb;0x07;0x41;0x39;0x4c;
  0xc0;0x04;0x75;0xf0;0x4d;0x85;0xc9;0x74;0x1d;0x49;0x83;0xe9;
  0x02;0x43;0x8b;0x14;0xc8;0x85;0xd2;0x78;0x0a;0x43;0x8b;0x4c;
  0xc8;0x04;0xe9;0xdf;0xfe;0xff;0xff;0x4f;0x8b;0x54;0xc8;0x08;
  0xeb;0xde;0xb8;0x01;0x00;0x00;0x00;0xc3];;

let HT_BIN_ALPHA_EXEC = X86_MK_EXEC_RULE ht_bin_alpha_mc;;

let ht_alpha_regs = new_definition
 `ht_alpha_regs = MAYCHANGE [RIP;RAX;RDX;RCX;R9;R10;R11] ,,
                  MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_alpha_slot = new_definition
 `ht_alpha_slot (work:int64) (n:int64) k = word_add work (word(8 * val n + k))`;;

let HT_ALPHA_CMP = prove
 (`!x:int64. (&(val x) - &268435456:int = &(val(word_sub x (word 268435456)))
                  <=> ~(val x < 268435456))`,
  GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;DIMINDEX_64;VAL_WORD;GSYM INT_OF_NUM_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;

let ht_alpha_rules = [HT_ALPHA_CMP;WORD_RULE
  `word_sub (word_add x (word 2)) (word 2):int64 = x`] @ ht_seek_rules;;

let ht_alpha_start =
  REWRITE_TAC[fst HT_BIN_ALPHA_EXEC;HT_BIN_SLOT_RAW;HT_BIN_INDEX_RAW;ht_alpha_regs;
              ht_alpha_slot;SOME_FLAGS;ADD_CLAUSES;ALL;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_alpha_split tm =
  RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules) THEN ASM_CASES_TAC tm THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th);;

let ht_alpha_steps l = X86_STEPS_TAC HT_BIN_ALPHA_EXEC l;;

let ht_alpha_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ([ht_seek_mark;ht_seek_low] @ ht_alpha_rules);;

let HT_ALPHA_START = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word pc)
     (\s. read RIP s = word(pc+6) /\ read R9 s = word 0 /\ read R10 s = word 0)
     (MAYCHANGE [RIP;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_alpha_start THEN ht_alpha_steps [1;2] THEN ht_alpha_finish);;

let HT_ALPHA_FAIL = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+252) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_alpha_start THEN ht_alpha_steps [1;2] THEN ht_alpha_finish);;

let HT_ALPHA_EQUAL = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+302) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_alpha_start THEN ht_alpha_steps [1;2] THEN ht_alpha_finish);;

let HT_ALPHA_TEST = prove
 (`!pc nodes (i:int32) (j:int32) flags mask used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+6) /\
          read RDI s = nodes /\ read RDX s = word_zx i /\ read RCX s = word_zx j /\
          read R9 s = used /\ read R10 s = mask /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = flags)
     (\s. read R9 s = used /\ read R10 s = mask /\
          (if j = i /\ word_and flags mask = word 0 then read RIP s = word(pc+268)
           else read RIP s = word(pc+27) /\ read RDX s = word_zx i /\
                read RCX s = word_zx j /\ read RAX s = word_shl (word_zx i) 4))
     ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps (1--4) THEN ht_alpha_split `(j:int32) = i` THENL
   [ht_alpha_steps [5;6] THEN ht_alpha_split `word_and (flags:int64) mask = word 0`;
    ALL_TAC] THEN ht_alpha_finish);;

let HT_ALPHA_INSPECT = prove
 (`!pc nodes (i:int32) (j:int32) u v mask used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+27) /\
          read RDI s = nodes /\ read RDX s = word_zx i /\ read RCX s = word_zx j /\
          read RAX s = word_shl (word_zx i) 4 /\ read R9 s = used /\ read R10 s = mask /\
          read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = u /\
          read (memory :> bytes32 (ht_bin_slot nodes j 0)) s = v)
     (\s. read R9 s = used /\ read R10 s = mask /\
          (if val u < 1610612736 then read RIP s = word(pc+215) /\
               read RDX s = word_zx i /\ read RCX s = word_zx j
           else if val used < 268435456 then
               read RIP s = word(pc+ (if bit 31 u then 129 else 69)) /\
               read R11 s = word_zx u /\ read RDX s = word_zx v /\
               read RAX s = word_shl (word_zx i) 4 /\ read RCX s = word_shl (word_zx j) 4
           else read RIP s = word(pc+252)))
     ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps (1--3) THEN
  ht_alpha_split `val(u:int32) < 1610612736` THENL [ht_alpha_finish;ALL_TAC] THEN
  ht_alpha_steps [4;5] THEN ht_alpha_split `val(used:int64) < 268435456` THENL
   [ht_alpha_steps (6--9) THEN ht_alpha_split `bit 31 (u:int32)`;ALL_TAC] THEN ht_alpha_finish);;
