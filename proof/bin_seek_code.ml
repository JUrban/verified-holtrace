(* Entry, control transfers and work stack of the free-variable walk. *)
needs "../../proof/bin_comb.ml";;

let ht_bin_seek_mc = define_assert_from_elf "ht_bin_seek_mc" "../bin_seek.o"
 [0x45;0x31;0xd2;0x89;0xf0;0x48;0xc1;0xe0;0x04;0x48;0x85;0x54;
  0x07;0x08;0x74;0x63;0x44;0x8b;0x1c;0x07;0x41;0x81;0xfb;0x00;
  0x00;0x00;0x60;0x72;0x2d;0x49;0x81;0xfa;0x00;0x00;0x00;0x08;
  0x73;0x62;0x8b;0x74;0x07;0x04;0x45;0x85;0xdb;0x78;0x12;0x43;
  0x89;0x34;0x91;0x44;0x89;0xde;0x81;0xe6;0xff;0xff;0xff;0x07;
  0x49;0xff;0xc2;0xeb;0xc2;0x47;0x89;0x1c;0x91;0x49;0xff;0xc2;
  0xeb;0xb9;0x39;0xce;0x74;0x25;0x45;0x85;0xc0;0x74;0x05;0x44;
  0x39;0xc6;0x75;0x1b;0x41;0x89;0xf3;0x41;0x81;0xcb;0x00;0x00;
  0x00;0x80;0x4c;0x89;0xd0;0x48;0x85;0xc0;0x74;0x1e;0x48;0xff;
  0xc8;0x45;0x39;0x1c;0x81;0x75;0xf2;0x4d;0x85;0xd2;0x74;0x16;
  0x49;0xff;0xca;0x43;0x8b;0x34;0x91;0x85;0xf6;0x78;0xf0;0xe9;
  0x7b;0xff;0xff;0xff;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;
  0xc3];;

let HT_BIN_SEEK_EXEC = X86_MK_EXEC_RULE ht_bin_seek_mc;;

let ht_seek_regs = new_definition
 `ht_seek_regs = MAYCHANGE [RIP;RAX;RSI;R10;R11] ,,
                 MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_seek_stack = new_definition
 `ht_seek_stack (work:int64) (n:int64) = word_add work (word(4 * val n))`;;

let ht_seek_mark = new_definition
 `ht_seek_mark (i:int32) = word_or i (word 2147483648)`;;

let ht_seek_low = new_definition
 `ht_seek_low (i:int32) = word_and i (word 134217727)`;;

let HT_SEEK_CMP64 = prove
 (`!x:int64. (&(val x) - &134217728:int = &(val(word_sub x (word 134217728)))
                  <=> ~(val x < 134217728))`,
  GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;DIMINDEX_64;VAL_WORD;GSYM INT_OF_NUM_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;

let ht_seek_rules =
  let cmp = SPEC `word 1610612736:int32` (GEN `y:int32` (SPEC_ALL HT_BIN_CMP))
            |> REWRITE_RULE[VAL_WORD;DIMINDEX_32] |> CONV_RULE NUM_REDUCE_CONV |> GEN_ALL in
  [GSYM NOT_LT;cmp;HT_SEEK_CMP64;WORD_RULE `word_sub (word_add x y) y:int64 = x`] @ ht_bin_guard_simp;;

let ht_seek_split tm =
  RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN ASM_CASES_TAC tm THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th);;

let ht_seek_start =
  REWRITE_TAC[fst HT_BIN_SEEK_EXEC;HT_BIN_SLOT_RAW;ht_seek_regs;ht_seek_stack;
              SOME_FLAGS;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_seek_finish =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ([ht_seek_mark;ht_seek_low] @ ht_seek_rules);;

let HT_SEEK_START = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word pc)
     (\s. read RIP s = word(pc+3) /\ read R10 s = word 0)
     (MAYCHANGE [RIP;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1] THEN ht_seek_finish);;

let HT_SEEK_FOUND = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+136) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN ht_seek_finish);;

let HT_SEEK_ABSENT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+142) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN ht_seek_finish);;

let ht_seek_visit_spec =
 `!pc nodes mask i head flags used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+3) /\
          read RDI s = nodes /\ read RSI s = word_zx i /\
          read RDX s = mask /\ read R10 s = used /\
          read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = head /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = flags)
     (\s. read R10 s = used /\
          (if word_and flags mask = word 0 then read RIP s = word(pc+115)
           else if val head < 1610612736 then
             read RIP s = word(pc+74) /\ read RSI s = word_zx i
           else if val used < 134217728 then
             read RIP s = word(pc+38) /\ read R11 s = word_zx head /\
             read RAX s = word_shl (word_zx i) 4
           else read RIP s = word(pc+136)))
     ht_seek_regs`;;

let HT_SEEK_VISIT = prove
 (ht_seek_visit_spec,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC [3;4] THEN
  ht_seek_split `word_and (flags:int64) mask = word 0` THENL [ht_seek_finish;ALL_TAC] THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC (5--7) THEN
  ht_seek_split `val(head:int32) < 1610612736` THENL [ht_seek_finish;ALL_TAC] THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC [8;9] THEN
  ht_seek_split `val(used:int64) < 134217728` THEN ht_seek_finish);;

let HT_SEEK_PUSH = prove
 (`!pc nodes work i head arg used.
    nonoverlapping (word pc,LENGTH ht_bin_seek_mc) (ht_seek_stack work used,4)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+38) /\
          read RDI s = nodes /\ read R9 s = work /\ read R10 s = used /\
          read RAX s = word_shl (word_zx i) 4 /\ read R11 s = word_zx head /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = arg)
     (\s. read RIP s = word(pc+3) /\ read R10 s = word_add used (word 1) /\
          read RSI s = word_zx (if bit 31 (head:int32) then arg else ht_seek_low head) /\
          read (memory :> bytes32 (ht_seek_stack work used)) s =
            (if bit 31 head then head else arg))
     (ht_seek_regs ,, MAYCHANGE [memory :> bytes32 (ht_seek_stack work used)])`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2;3] THEN
  ht_seek_split `bit 31 (head:int32)` THENL
   [X86_STEPS_TAC HT_BIN_SEEK_EXEC (4--6);
    X86_STEPS_TAC HT_BIN_SEEK_EXEC (4--8)] THEN ht_seek_finish);;

let HT_SEEK_LEAF = prove
 (`!pc (i:int32) (skip:int32) (want:int32) used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+74) /\
          read RSI s = word_zx i /\ read RCX s = word_zx skip /\
          read R8 s = word_zx want /\ read R10 s = used)
     (\s. read R10 s = used /\
          (if i = skip \/ ~(want = word 0) /\ ~(want = i)
           then read RIP s = word(pc+115)
           else read RIP s = word(pc+101) /\ read R11 s = word_zx (ht_seek_mark i) /\
                read RAX s = used))
     ht_seek_regs`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN
  ht_seek_split `(i:int32) = skip` THENL [ht_seek_finish;ALL_TAC] THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC [3;4] THEN
  ht_seek_split `(want:int32) = word 0` THENL
   [X86_STEPS_TAC HT_BIN_SEEK_EXEC (5--7) THEN ht_seek_finish;
    X86_STEPS_TAC HT_BIN_SEEK_EXEC [5;6] THEN
    ht_seek_split `(want:int32) = i` THENL
     [X86_STEPS_TAC HT_BIN_SEEK_EXEC (7--9);ALL_TAC] THEN ht_seek_finish]);;

let HT_SEEK_SCAN_EMPTY = prove
 (`!pc. ensures x86
    (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+101) /\
         read RAX s = word 0)
    (\s. read RIP s = word(pc+136))
    ht_seek_regs`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN ht_seek_finish);;

let HT_SEEK_SCAN_ONE = prove
 (`!pc work k (m:int32) (a:int32) used. ~(word_add k (word 1):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+101) /\
          read R9 s = work /\ read R10 s = used /\ read R11 s = word_zx m /\
          read RAX s = word_add k (word 1) /\
          read (memory :> bytes32 (ht_seek_stack work k)) s = a)
     (\s. read R10 s = used /\
          (if a = m then read RIP s = word(pc+115)
           else read RIP s = word(pc+101) /\ read R11 s = word_zx m /\ read RAX s = k))
     ht_seek_regs`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN
  UNDISCH_THEN `~(word_add k (word 1):int64 = word 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_seek_rules))) THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC [3] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC [4;5] THEN ht_seek_split `(a:int32) = m` THEN ht_seek_finish);;

let HT_SEEK_POP_EMPTY = prove
 (`!pc. ensures x86
    (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+115) /\
         read R10 s = word 0)
    (\s. read RIP s = word(pc+142))
    ht_seek_regs`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN ht_seek_finish);;

let HT_SEEK_POP_ONE = prove
 (`!pc work k (a:int32). ~(word_add k (word 1):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_seek_mc /\ read RIP s = word(pc+115) /\
          read R9 s = work /\ read R10 s = word_add k (word 1) /\
          read (memory :> bytes32 (ht_seek_stack work k)) s = a)
     (\s. read R10 s = k /\ read RSI s = word_zx a /\
          read RIP s = (if bit 31 a then word(pc+115) else word(pc+3)))
     ht_seek_regs`,
  ht_seek_start THEN X86_STEPS_TAC HT_BIN_SEEK_EXEC [1;2] THEN
  UNDISCH_THEN `~(word_add k (word 1):int64 = word 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_seek_rules))) THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC [3] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  X86_STEPS_TAC HT_BIN_SEEK_EXEC (4--6) THEN ht_seek_split `bit 31 (a:int32)` THENL
   [ALL_TAC; X86_STEPS_TAC HT_BIN_SEEK_EXEC [7]] THEN ht_seek_finish);;
