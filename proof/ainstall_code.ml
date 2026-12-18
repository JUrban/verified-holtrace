(* Exact calls from the A payload through validation and construction
   to the checked directory stores. Both failure paths return zero. *)
needs "../../proof/ainsert.ml";;

let ht_ainstall_mc = define_assert_from_elf "ht_ainstall_mc" "../ainstall.o"
 ([0xe8;0x4e;0x02;0x00;0x00;0x48;0x85;0xc0;0x74;0x0a;0xe8;0xae;
   0x00;0x00;0x00;0x48;0x85;0xc0;0x75;0x01;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_ainsert_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_atypes_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_acheck_mc))));;

let HT_AINSTALL_EXEC = X86_MK_EXEC_RULE ht_ainstall_mc;;
let HT_AL_INSERT_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ainstall_mc ht_ainsert_mc 21;;
let HT_AL_TYPES_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ainstall_mc ht_atypes_mc 189;;
let HT_AL_CHECK_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ainstall_mc ht_acheck_mc 595;;

let ht_al_entry = new_definition
 `ht_al_entry pc stack ra arr a bs tbl ctx buf k nt nm nth s <=>
    bytes_loaded s (word pc) ht_ainstall_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read R15 s = arr /\ read RBX s = ctx /\ read R13 s = buf /\ read RCX s = word k /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word nth /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let HT_AL_OPEN = prove
 (`!pc stack ra arr a bs tbl ctx buf k nt nm nth.
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,2899);(a,LENGTH bs);(tbl,512);(ctx,480)] ==>
    ensures x86
     (\s. ht_al_entry pc stack ra arr a bs tbl ctx buf k nt nm nth s)
     (\s. ht_ck_entry (pc+595) (word_sub stack (word 8)) (word(pc+5))
           arr a bs tbl ctx buf k nt nm nth s)
     (ht_ck_push stack)`,
  REWRITE_TAC[ALL;ht_ck_push;ht_al_entry;ht_ck_entry;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_AINSTALL_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AL_CHECK_BYTES) THEN ASM_REWRITE_TAC[]);;

let HT_AL_BAD = prove
 (`!pc stack ra off. off = 5 \/ off = 15 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ainstall_mc /\ read RIP s = word(pc+off) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_ck_branch`,
  REWRITE_TAC[ht_ck_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN X86_SIM_TAC HT_AINSTALL_EXEC (1--3));;

let ht_al_call = new_definition
 `ht_al_call stack = MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let HT_AL_CALL = prove
 (`!pc stack ctx idx args u.
    nonoverlapping (word_sub stack (word 8),8) (word pc,2899) /\ ~(word idx:int64 = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ainstall_mc /\ read RIP s = word(pc+5) /\ read RSP s = stack /\
          read RBX s = ctx /\ read RAX s = word idx /\ read R11 s = args /\ read R14 s = word u)
     (\s. ht_at_entry (pc+189) (word_sub stack (word 8)) (word(pc+15)) ctx idx args u s)
     (ht_al_call stack)`,
  REWRITE_TAC[ht_al_call;ht_at_entry;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AINSTALL_EXEC (1--3) THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AL_TYPES_BYTES) THEN ASM_REWRITE_TAC[]);;

let HT_AL_GO = prove
 (`!pc stack x0. ~(x0 = word 0) ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_ainstall_mc /\ read RIP s = word(pc+15) /\ read RSP s = stack /\
          read RAX s = x0)
     (\s. read RIP s = word(pc+21) /\ read RSP s = stack)
     ht_ck_branch`,
  REWRITE_TAC[ht_ck_branch;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN X86_SIM_TAC HT_AINSTALL_EXEC [1;2]);;

let HT_AL_CALL_FRAME = prove
 (`!stack s t. ht_al_call stack s t ==> ht_nm_frame stack s t`,
  ht_nm_frame_tac [ht_al_call]);;

let HT_AL_GATE_FRAME = prove
 (`!s t. ht_ck_branch s t ==>
    ht_chn_regs s t /\ read RAX t = read RAX s /\ read R11 t = read R11 s /\
    read memory t = read memory s`,
  REWRITE_TAC[ht_ck_branch;ht_chn_regs] THEN HT_READ_FRAME_TAC);;
