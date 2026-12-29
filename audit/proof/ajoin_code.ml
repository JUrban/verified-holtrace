(* Call the reader with the scratch pointer saved. On success skip
   the three non-parameter rows before entering the second pass. *)
needs "../../proof/ajoin_fact.ml";;

let ht_ajoin_mc = define_assert_from_elf "ht_ajoin_mc" "../ajoin.o"
 ([0x41;0x57;0xe8;0x18;0x00;0x00;0x00;0x5f;0x48;0x85;0xc0;0x74;
   0x11;0x49;0x83;0xec;0x03;0x49;0x83;0xc5;0x30;0xe8;0x2a;0x03;
   0x00;0x00;0x49;0x83;0xed;0x30;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_aintro_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_aparam_mc))));;

let HT_AJOIN_EXEC = X86_MK_EXEC_RULE ht_ajoin_mc;;
let HT_AJ_INTRO_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ajoin_mc ht_aintro_mc 31;;
let HT_AJ_PARAM_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ajoin_mc ht_aparam_mc 836;;

let ht_aj_entry = new_definition
 `ht_aj_entry pc stack ra arr a bs tbl ctx buf k nt nm nth s <=>
    bytes_loaded s (word pc) ht_ajoin_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read R15 s = arr /\ read RBX s = ctx /\ read R13 s = buf /\ read RCX s = word k /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word nth /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let ht_aj_push = new_definition
 `ht_aj_push stack = MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16))]`;;

let ht_aj_call = new_definition
 `ht_aj_call stack = MAYCHANGE [RIP;RSP;RDI;R12;R13] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_aj_return = new_definition
 `ht_aj_return = MAYCHANGE [RIP;RSP;RDI;R13] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_aj_room = new_definition
 `ht_aj_room pc stack a bs tbl ctx buf k <=>
    ht_ai_room (pc+31) (word_sub stack (word 16)) a bs tbl ctx buf k /\
    ALL (nonoverlapping (word_sub stack (word 112),112))
      [(word pc:int64,1965);(a:int64,LENGTH bs);(tbl,512);(ctx,216)] /\
    ALL (nonoverlapping (buf:int64,16*k))
      [(word pc,1965);(word_sub stack (word 112),120)]`;;

let ht_aj_push_spec =
 `!pc stack ra arr a bs tbl ctx buf k nt nm nth.
    ht_aj_room pc stack a bs tbl ctx buf k ==>
    ensures x86
     (\s. ht_aj_entry pc stack ra arr a bs tbl ctx buf k nt nm nth s)
     (\s. ht_ai_entry (pc+31) (word_sub stack (word 16)) (word(pc+7))
                    a bs tbl ctx buf k nt nm nth s /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = arr)
     (ht_aj_push stack)`;;

let HT_AJ_PUSH = prove
 (ht_aj_push_spec,
  REWRITE_TAC[ht_aj_room;ht_ai_room;ht_aj_push;ht_ai_entry;ht_aj_entry;ALL;
    ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_AJOIN_EXEC [1;2] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_pa_offsets) THEN
  ENSURES_FINAL_STATE_TAC THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AJ_INTRO_BYTES) THEN
  ASM_REWRITE_TAC[]);;

let HT_AJ_CALL = prove
 (`!pc stack arr buf n. nonoverlapping (word pc,1965) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ajoin_mc /\ read RIP s = word(pc+7) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = arr /\
          read RAX s = word 1 /\ read R13 s = buf /\ read R12 s = word(3+n))
     (\s. read RIP s = word(pc+836) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+26) /\
          read RDI s = arr /\ read R13 s = word_add buf (word 48) /\ read R12 s = word n)
     (ht_aj_call stack)`,
  REWRITE_TAC[ht_aj_call;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AJOIN_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_pa_offsets) THEN X86_STEPS_TAC HT_AJOIN_EXEC (2--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_AJ_FAIL = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_ajoin_mc /\ read RIP s = word(pc+7) /\
          read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_aj_return`,
  REWRITE_TAC[ht_aj_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AJOIN_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_pa_offsets) THEN X86_STEPS_TAC HT_AJOIN_EXEC (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_AJ_RETURN = prove
 (`!pc stack ra buf. ensures x86
     (\s. bytes_loaded s (word pc) ht_ajoin_mc /\ read RIP s = word(pc+26) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read R13 s = word_add buf (word 48))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read R13 s = buf)
     ht_aj_return`,
  REWRITE_TAC[ht_aj_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_AJOIN_EXEC [1;2] THEN CONV_TAC WORD_RULE);;
