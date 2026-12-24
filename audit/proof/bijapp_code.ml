(* The same prefix tests both function applications in a subset
   equation. Fall through to the existing namespace and suffix test. *)
needs "../../proof/defhead_equation.ml";;
needs "../../proof/bijection_store.ml";;

let ht_bijapp_mc = define_assert_from_elf "ht_bijapp_mc" "../bijapp.o"
 ([0x48;0x8b;0x53;0x40;0x49;0xff;0xc8;0x49;0xc1;0xe0;0x04;0x4a;
   0x8b;0x04;0x02;0x49;0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;
   0xfa;0x02;0x74;0x03;0x31;0xc0;0xc3;0x41;0x89;0xc1;0x41;0x81;
   0xe1;0xff;0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;0x41;0x89;0xc0;
   0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x48;0x8b;0x3b;0x48;0x8b;
   0x4e;0x08;0x48;0x8b;0x36;0x41;0xbb;0x63;0x00;0x00;0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_defhead_mc))));;

let HT_BIJAPP_EXEC = X86_MK_EXEC_RULE ht_bijapp_mc;;

let HT_BA_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijapp_mc ht_defhead_mc 71;;

let ht_ba_changes = new_definition
 `ht_ba_changes = MAYCHANGE [RIP;RSP;RAX;RDX;RDI;RSI;RCX;R8;R9;R10;R11] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_BA_KEEP = prove
 (`!s t. ht_ba_changes s t ==> ht_dh_post s t`,
  REWRITE_TAC[ht_ba_changes;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_ba_head_spec =
 `!pc stack ra ctx nb mb i q p n x. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijapp_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R8 s = i /\ read RSI s = q /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 q) s = p /\
          read (memory :> bytes64 (word_add q (word 8))) s = n /\
          read (memory :> bytes64 (ht_key_addr mb i)) s = x)
     (\s. if word_ushr x 62 = word 2 then
             bytes_loaded s (word(pc+71)) ht_defhead_mc /\ read RIP s = word(pc+71) /\
             read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
             read R8 s = ht_hi31 x /\ read R9 s = ht_lo31 x /\
             read RDI s = nb /\ read RDX s = mb /\ read RSI s = p /\
             read RCX s = n /\ read R11 s = word 99
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_ba_changes`;;

let HT_BA_HEAD = prove
 (ht_ba_head_spec,
  REWRITE_TAC[ht_ba_changes;SOME_FLAGS;ht_key_addr;ht_hi31;ht_lo31] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_BIJAPP_EXEC (1--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC `word_ushr (x:int64) 62 = word 2` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_BIJAPP_EXEC [8] THENL
   [X86_STEPS_TAC HT_BIJAPP_EXEC (9--17) THEN ENSURES_FINAL_STATE_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BA_BYTES) THEN ASM_REWRITE_TAC[HT_GOAL_ZX];
    X86_STEPS_TAC HT_BIJAPP_EXEC [9;10] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
