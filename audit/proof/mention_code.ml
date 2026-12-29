(* The reverse parameter check searches the entire predicate DAG,
   including the types of bound variables. The work list shares the
   representation and memory bounds of the closure check. *)
needs "../../proof/seal_return.ml";;

let ht_mention_mc = define_assert_from_elf "ht_mention_mc" "../mention.o"
  [0x4c;0x8d;0xbc;0x24;0x00;0x00;0xd0;0xff;0x45;0x31;0xf6;0x45;
   0x31;0xc9;0xbd;0x00;0x00;0x00;0x01;0x48;0x85;0xed;0x74;0x78;
   0x48;0xff;0xcd;0x4c;0x89;0xc0;0x48;0xff;0xc8;0x48;0xc1;0xe0;
   0x04;0x4d;0x85;0xc9;0x74;0x23;0x49;0x39;0xd0;0x74;0x64;0x4c;
   0x8b;0x14;0x07;0x4d;0x85;0xd2;0x78;0x26;0x4d;0x85;0xf6;0x74;
   0x53;0x49;0xff;0xce;0x4f;0x8b;0x0c;0xf7;0x45;0x89;0xc8;0x49;
   0xc1;0xe9;0x20;0xeb;0xc6;0x4c;0x8b;0x14;0x06;0x4d;0x85;0xd2;
   0x78;0x08;0x41;0xb9;0x01;0x00;0x00;0x00;0xeb;0x26;0x49;0x81;
   0xfe;0x00;0x00;0x03;0x00;0x73;0x29;0x4c;0x89;0xd0;0x48;0xc1;
   0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;0x4d;0x89;0xcb;0x49;0xc1;
   0xe3;0x20;0x4c;0x01;0xd8;0x4b;0x89;0x04;0xf7;0x49;0xff;0xc6;
   0x4d;0x89;0xd0;0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0xeb;0x83;
   0x31;0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;0xc3];;

let HT_MENTION_EXEC = X86_MK_EXEC_RULE ht_mention_mc;;

let ht_mn_next = new_definition
 `ht_mn_next pc k i s <=>
    read RIP s = word(pc+19) /\ read R9 s = k /\ read R8 s = i`;;

let ht_mn_start = new_definition
 `ht_mn_start = MAYCHANGE [RIP;R15;R14;R9;RBP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_MN_START = prove
 (`!pc stack tm. ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read R8 s = tm)
     (\s. ht_mn_next pc (word 0) tm s /\ read R14 s = word 0 /\
          read R15 s = ht_visit_area stack /\ read RBP s = word 16777216) ht_mn_start`,
  REWRITE_TAC[ht_mn_next;ht_mn_start;SOME_FLAGS;ht_visit_area] THEN
  REWRITE_TAC[WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REPEAT GEN_TAC THEN X86_SIM_TAC HT_MENTION_EXEC (1--4));;

let HT_MN_START_KEEP = prove
 (`!s t. ht_mn_start s t ==> read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ ht_claim_regs s t /\
    read memory t = read memory s`,
  REWRITE_TAC[ht_mn_start;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_mn_read = new_definition
 `ht_mn_read = MAYCHANGE [RIP;RBP;RAX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_MN_READ_KEEP = prove
 (`!s t. ht_mn_read s t ==> read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\ ht_claim_regs s t /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_mn_read;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_mn_fetch_spec =
 `!pc tb mb q fuel k i x. ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ ht_mn_next pc k i s /\
          read RDI s = tb /\ read RSI s = mb /\ read RDX s = q /\ read RBP s = fuel /\
          read (memory :> bytes64 (ht_key_addr (if k = word 0 then mb else tb) i)) s = x)
     (\s. if fuel = word 0 then read RIP s = word(pc+144)
          else if ~(k = word 0) /\ i = q then read RIP s = word(pc+147)
          else read RBP s = word_sub fuel (word 1) /\
               (if ival x < &0 then read RIP s = word(pc+94) /\ read R9 s = k /\ read R10 s = x
                else if k = word 0 then ht_mn_next pc (word 1) (ht_lo31 x) s
                else read RIP s = word(pc+56))) ht_mn_read`;;

let ht_mn_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_MENTION_EXEC [n];;

let HT_MN_FETCH = prove
 (ht_mn_fetch_spec,
  REWRITE_TAC[ht_mn_read;ht_mn_next;SOME_FLAGS;ht_key_addr;ht_lo31] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MENTION_EXEC [1] THEN ht_mn_branch `fuel:int64 = word 0` 2 THENL
   [ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_MENTION_EXEC (3--7) THEN ht_mn_branch `k:int64 = word 0` 8 THENL
   [X86_STEPS_TAC HT_MENTION_EXEC [9;10] THEN ht_mn_branch `ival (x:int64) < &0` 11 THENL
     [ALL_TAC;X86_STEPS_TAC HT_MENTION_EXEC (12--16)];
    X86_STEPS_TAC HT_MENTION_EXEC [9] THEN ht_mn_branch `i:int64 = q` 10 THENL
     [ALL_TAC;X86_STEPS_TAC HT_MENTION_EXEC [11;12] THEN ht_mn_branch `ival (x:int64) < &0` 13]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MN_POP = prove
 (`!pc w d i. d < 196608 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ read RIP s = word(pc+56) /\
          read R14 s = word(SUC d) /\ read R15 s = w /\
          read (memory :> bytes64 (ht_cell w d)) s = i)
     (\s. ht_mn_next pc (word_ushr i 32) (ht_seal_id i) s /\ read R14 s = word d)
     ht_seal_pop`,
  REWRITE_TAC[ht_seal_pop;ht_mn_next;SOME_FLAGS;ht_cell;ht_seal_id] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d /\ ~(word(SUC d):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `d < 196608 ==> d < 2 EXP 64 /\ SUC d < 2 EXP 64`] THEN
    ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MENTION_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  X86_STEPS_TAC HT_MENTION_EXEC [2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ADD1;WORD_RULE
    `word_sub (word(d+1)) (word 1):int64 = word d`]) THEN
  X86_STEPS_TAC HT_MENTION_EXEC (4--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_mn_pair_spec =
 `!pc w d k x. d < 196608 /\ nonoverlapping (word pc,153) (ht_cell w d,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ read RIP s = word(pc+94) /\
          read R14 s = word d /\ read R15 s = w /\ read R9 s = k /\ read R10 s = x)
     (\s. ht_mn_next pc k (ht_lo31 x) s /\ read R14 s = word(SUC d) /\
          read (memory :> bytes64 (ht_cell w d)) s = ht_seal_word k (ht_hi31 x))
     (ht_seal_write (ht_cell w d) 8 R14)`;;

let HT_MN_PAIR = prove
 (ht_mn_pair_spec,
  REWRITE_TAC[ht_seal_write;ht_mn_next;SOME_FLAGS;ht_cell;ht_hi31;ht_lo31;ht_seal_word] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word d:int64) = d` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MENTION_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `d < 196608`]) THEN
  X86_STEPS_TAC HT_MENTION_EXEC (2--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;WORD_ADD_SYM]);;

let HT_MN_FULL = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ read RIP s = word(pc+94) /\
          read R14 s = word 196608)
     (\s. read RIP s = word(pc+144)) ht_seal_ro`,
  REWRITE_TAC[ht_seal_ro;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_MENTION_EXEC [1;2]);;

let HT_MN_END = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ read RIP s = word(pc+56) /\
          read R14 s = word 0)
     (\s. read RIP s = word(pc+144)) ht_seal_ro`,
  REWRITE_TAC[ht_seal_ro;SOME_FLAGS] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MENTION_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MN_RETURN = prove
 (`!pc stack ra ok. ensures x86
     (\s. bytes_loaded s (word pc) ht_mention_mc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          read RIP s = word(pc + (if ok then 147 else 144)))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_sm_return_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN BOOL_CASES_TAC `ok:bool` THEN
  REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_MENTION_EXEC [1;2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
