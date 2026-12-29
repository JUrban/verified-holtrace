(* The count includes the initial ind type. The D reference counts
   only subset declarations. No suffix of the operand may remain. *)
needs "../../proof/index_contract.ml";;
needs "../../proof/ainstall.ml";;

let ht_dread_mc = define_assert_from_elf "ht_dread_mc" "../dread.o"
 ([0x48;0x8b;0x8b;0xd0;0x01;0x00;0x00;0x48;0xff;0xc9;0x48;0x8b;
   0x93;0x90;0x00;0x00;0x00;0xe8;0x19;0x00;0x00;0x00;0x48;0x85;
   0xd2;0x75;0x11;0x48;0x83;0xc0;0x03;0x48;0x89;0x83;0x88;0x01;
   0x00;0x00;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_index_mc))));;

let HT_DREAD_EXEC = X86_MK_EXEC_RULE ht_dread_mc;;

let HT_DR_EXACT = prove
 (`!n xs s. ht_id_contract n xs s /\ read RDX s = word 0 ==>
    ?i. i < n /\ ht_read_index n xs = SOME(i,[]) /\ read RAX s = word i`,
  REWRITE_TAC[ht_id_contract;HT_READ_INDEX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i ys. ht_index n xs i ys` (X_CHOOSE_THEN `i:num`
      (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `read RDX s = word 0`]) THEN
    FIRST_X_ASSUM (MP_TAC o check(is_iff o concl)) THEN CONV_TAC WORD_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`ys:num list`]) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN STRIP_TAC THEN EXISTS_TAC `i:num` THEN
  SUBGOAL_THEN `ys:num list = []` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL];ASM_MESON_TAC[WORD_VAL]]);;

let ht_dr_changes = new_definition
 `ht_dr_changes ctx stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_add ctx (word 392))]`;;

let ht_dr_code_spec =
 `!pc stack ra ctx tbl a bs n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,339);(a,LENGTH bs);(tbl,512)] /\
    ALL (nonoverlapping (word_add ctx (word 392),8)) [(word pc,339);(stack,8)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_dread_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(SUC n) /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?i. i < n /\ ht_read_index n (MAP val bs) = SOME(i,[]) /\
                read (memory :> bytes64 (word_add ctx (word 392))) s = word(3+i)))
     (ht_dr_changes ctx stack)`;;

let HT_DR_CODE = prove
 (ht_dr_code_spec,
  REWRITE_TAC[ht_dr_changes;ALL;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_DREAD_EXEC (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD1;WORD_RULE `word_sub (word(n+1)) (word 1):int64 = word n`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_dread_mc,HT_DREAD_EXEC,47,ht_index_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_INDEX_CONTRACT)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`n:num`;
    `pc+47`;`word_sub stack (word 8):int64`;`word(pc+22):int64`] 5 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`]) THEN
  ASM_CASES_TAC `read RDX s5 = word 0` THENL
   [MP_TAC(INST [`s5:x86state`,`s:x86state`;`MAP val (bs:byte list)`,`xs:num list`] (SPEC_ALL HT_DR_EXACT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    X86_STEPS_TAC HT_DREAD_EXEC (6--11) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY MONOTONE_MAYCHANGE_TAC THEN DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ABBREV_TAC `leftover:int64 = read RDX s5` THEN X86_STEPS_TAC HT_DREAD_EXEC [6] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0;ASSUME `~(leftover:int64 = word 0)`]) THEN
    X86_STEPS_TAC HT_DREAD_EXEC (7--9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY MONOTONE_MAYCHANGE_TAC]);;
