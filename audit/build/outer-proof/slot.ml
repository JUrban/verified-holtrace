(* Translate the decoder distance to the physical index used by pending rules. *)
needs "../outer-proof/pending.ml";;

let ht_slot_mc = define_assert_from_elf "ht_slot_mc" "../slot.o"
 ([0x51;0xe8;0x08;0x00;0x00;0x00;0x59;0x48;0xf7;0xd0;0x48;0x01;
   0xc8;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_index_mc))));;

let HT_SLOT_EXEC = X86_MK_EXEC_RULE ht_slot_mc;;

let HT_SLOT_WORD = prove
 (`!n i. i < n ==>
    word_add (word_not (word i)) (word n):int64 = word(n - 1 - i)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [MATCH_MP (ARITH_RULE `i < n ==> n = (n - 1 - i) + i + 1`) (ASSUME `i < n`)] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let ht_slot_spec =
 `!bs a tbl n pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
      [(word pc,LENGTH ht_slot_mc); (a,LENGTH bs); (tbl,512)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_slot_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word n] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_id_result (ht_decode_slot n (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16))])`;;

let HT_SLOT_SUBROUTINE = prove
 (ht_slot_spec,
  REWRITE_TAC[ALL;fst HT_SLOT_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SLOT_EXEC [1;2] THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_slot_mc,HT_SLOT_EXEC,14,ht_index_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_INDEX_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc + 14`;`word_sub stack (word 16):int64`;`word(pc+6):int64`] 3 THEN
  HT_PAIR_STACK_TAC THEN
  UNDISCH_TAC `ht_id_result (ht_read_index n (MAP val (bs:byte list))) s3` THEN
  MP_TAC(ISPEC `ht_read_index n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_id_result;FST;SND] THEN
  STRIP_TAC THEN X86_STEPS_TAC HT_SLOT_EXEC [4] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_SLOT_EXEC [5;6;7] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_decode_slot;ht_bind;ht_id_result;FST;SND] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX o REWRITE_RULE[HT_READ_INDEX]) THEN
  ASM_SIMP_TAC[HT_SLOT_WORD]);;
