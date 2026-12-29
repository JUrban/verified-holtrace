(* The shared inverse check for both subset claims. Save the two
   name rows, right operand and expected user name across the calls. *)
needs "../../proof/bijapp.ml";;

let ht_bijcore_mc = define_assert_from_elf "ht_bijcore_mc" "../bijcore.o"
 ([0x41;0x53;0x41;0x51;0x41;0x57;0x41;0x56;0x4c;0x89;0xf6;0xe8;
   0x54;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x48;0x48;0x8b;0x3c;
   0x24;0x48;0x3b;0x4f;0x18;0x75;0x3e;0x48;0x8b;0x74;0x24;0x08;
   0xe8;0x3b;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x2f;0x48;0x8b;
   0x7c;0x24;0x08;0x48;0x3b;0x4f;0x18;0x75;0x24;0x4c;0x3b;0x44;
   0x24;0x10;0x75;0x1d;0x48;0x8b;0x74;0x24;0x18;0x48;0x83;0xc4;
   0x20;0x48;0x8b;0x53;0x40;0x48;0x8b;0x3b;0xb9;0x01;0x00;0x00;
   0x00;0x41;0xbb;0x76;0x00;0x00;0x00;0xeb;0x4e;0x48;0x83;0xc4;
   0x20;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijapp_mc))));;

let HT_BIJCORE_EXEC = X86_MK_EXEC_RULE ht_bijcore_mc;;

let HT_BC_APP_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijcore_mc ht_bijapp_mc 100;;
let HT_BC_VAR_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijcore_mc ht_defhead_mc 171;;

let ht_bc_push = new_definition
 `ht_bc_push stack = MAYCHANGE [RIP;RSP;RSI] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32));
               memory :> bytes64 (word_sub stack (word 40))]`;;

let ht_bc_next = new_definition
 `ht_bc_next stack = MAYCHANGE [RIP;RSP;RSI] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 40))]`;;

let ht_bc_gate = new_definition
 `ht_bc_gate = MAYCHANGE [RIP;RDI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_bc_branch = new_definition
 `ht_bc_branch = MAYCHANGE [RIP;RDI;RSP;RAX;RDX;RCX;R11;RSI] ,, MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [events]`;;

let ht_bc_saved = new_definition
 `ht_bc_saved stack q w j p s <=>
    read (memory :> bytes64 (word_sub stack (word 32))) s = q /\
    read (memory :> bytes64 (word_sub stack (word 24))) s = w /\
    read (memory :> bytes64 (word_sub stack (word 16))) s = j /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = p`;;

let ht_bc_offsets =
 [ARITH_RULE `8+24=32 /\ 32+8=40 /\ 8+32=40 /\ 16+24=40 /\ 24+16=40`;
  WORD_RULE `word_add (word_sub (x:int64) (word 40)) (word 8) = word_sub x (word 32)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 32)) (word 8) = word_sub x (word 24)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 32)) (word 16) = word_sub x (word 16)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 32)) (word 24) = word_sub x (word 8)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 32)) (word 32) = x`] @ ht_pa_offsets;;

let ht_bc_finish =
  RULE_ASSUM_TAC(REWRITE_RULE ht_bc_offsets) THEN ASM_REWRITE_TAC ht_bc_offsets THEN
  TRY MONOTONE_MAYCHANGE_TAC;;

let HT_BC_OPEN = prove
 (`!pc stack q w j p. nonoverlapping (word pc,283) (word_sub stack (word 40),40) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read R14 s = q /\ read R15 s = w /\ read R9 s = j /\ read R11 s = p)
     (\s. read RIP s = word(pc+100) /\ read RSP s = word_sub stack (word 40) /\ read RSI s = q /\
          read (memory :> bytes64 (word_sub stack (word 40))) s = word(pc+16) /\
          ht_bc_saved stack q w j p s)
     (ht_bc_push stack)`,
  REWRITE_TAC[ht_bc_push;ht_bc_saved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X86_SIM_TAC HT_BIJCORE_EXEC (1--6) THEN ht_bc_finish);;

let HT_BC_NEXT = prove
 (`!pc stack q w j p. nonoverlapping (word pc,283) (word_sub stack (word 40),40) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\ read RIP s = word(pc+31) /\
          read RSP s = word_sub stack (word 32) /\ ht_bc_saved stack q w j p s)
     (\s. read RIP s = word(pc+100) /\ read RSP s = word_sub stack (word 40) /\ read RSI s = w /\
          read (memory :> bytes64 (word_sub stack (word 40))) s = word(pc+41) /\
          ht_bc_saved stack q w j p s)
     (ht_bc_next stack)`,
  REWRITE_TAC[ht_bc_next;ht_bc_saved;GSYM (el 2 ht_bc_offsets)] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BIJCORE_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_bc_offsets) THEN X86_STEPS_TAC HT_BIJCORE_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ht_bc_finish);;

let HT_BC_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\ read RIP s = word(pc+93) /\
          read RSP s = word_sub stack (word 32) /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_bc_branch`,
  REWRITE_TAC[ht_bc_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BIJCORE_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_bc_offsets) THEN X86_STEPS_TAC HT_BIJCORE_EXEC [3] THEN
  ENSURES_FINAL_STATE_TAC THEN ht_bc_finish);;

let ht_bc_gate_spec =
 `!pc stack q w j p second result ty expected.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\
          read RIP s = word(pc+(if second then 41 else 16)) /\
          read RSP s = word_sub stack (word 32) /\ ht_bc_saved stack q w j p s /\
          read RAX s = result /\ read RCX s = ty /\
          read (memory :> bytes64 (word_add (if second then w else q) (word 24))) s = expected)
     (\s. read RIP s = word(pc+93) \/
          read RIP s = word(pc+(if second then 57 else 31)) /\
          ~(result = word 0) /\ ty = expected)
     ht_bc_gate`;;

let ht_bc_test n test =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_BIJCORE_EXEC [n];;

let HT_BC_GATE = prove
 (ht_bc_gate_spec,
  REWRITE_TAC[ht_bc_gate;ht_bc_saved;SOME_FLAGS;GSYM (el 2 ht_bc_offsets)] THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `second:bool` THEN REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BIJCORE_EXEC [1] THEN
  ht_bc_test 2 `result:int64 = word 0` THEN
  TRY (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X86_STEPS_TAC HT_BIJCORE_EXEC [3;4] THEN ht_bc_test 5 `ty:int64 = expected` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_bc_var_spec =
 `!pc stack q w j p ctx nb mb id. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijcore_mc /\ read RIP s = word(pc+57) /\
          read RSP s = word_sub stack (word 32) /\ ht_bc_saved stack q w j p s /\
          read R8 s = id /\ read RBX s = ctx /\ read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb)
     (\s. read RIP s = word(pc+93) /\ read RSP s = word_sub stack (word 32) \/
          read RIP s = word(pc+171) /\ id = j /\ read RSP s = stack /\
          read RSI s = p /\ read R11 s = word 118 /\ read RCX s = word 1 /\
          read RDI s = nb /\ read RDX s = mb /\ read R8 s = j)
     ht_bc_branch`;;

let HT_BC_VAR = prove
 (ht_bc_var_spec,
  REWRITE_TAC[ht_bc_branch;ht_bc_saved;SOME_FLAGS;GSYM(el 3 ht_bc_offsets);GSYM(el 4 ht_bc_offsets)] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BIJCORE_EXEC [1] THEN
  ht_bc_test 2 `id:int64 = j` THENL
   [X86_STEPS_TAC HT_BIJCORE_EXEC (3--9);ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ht_bc_finish);;

let HT_BC_PUSH_FRAME = prove
 (`!stack s t. ht_bc_push stack s t \/ ht_bc_next stack s t ==>
    ht_claim_regs s t /\ read R8 t = read R8 s /\
    ht_protected [(word_sub stack (word 40),40)] s t`,
  REWRITE_TAC[ht_bc_push;ht_bc_next;ht_claim_regs;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
     TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_BC_GATE_FRAME = prove
 (`!s t. ht_bc_gate s t ==> ht_dh_post s t /\ read RSP t = read RSP s /\ read R8 t = read R8 s`,
  REWRITE_TAC[ht_bc_gate;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_BC_BRANCH_FRAME = prove
 (`!s t. ht_bc_branch s t ==> ht_dh_post s t`,
  REWRITE_TAC[ht_bc_branch;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;
