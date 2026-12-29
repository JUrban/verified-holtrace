(* The payload checker returns its descriptor and slots in precisely
   the registers consumed by the name guard. *)
needs "../../proof/ajoin.ml";;
needs "../../proof/anames.ml";;

let ht_acheck_mc = define_assert_from_elf "ht_acheck_mc" "../acheck.o"
 ([0xe8;0x4e;0x01;0x00;0x00;0x48;0x85;0xc0;0x75;0x01;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_anames_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_ajoin_mc))));;

let HT_ACHECK_EXEC = X86_MK_EXEC_RULE ht_acheck_mc;;

let HT_CK_PAYLOAD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_acheck_mc ht_ajoin_mc 339;;
let HT_CK_NAMES_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_acheck_mc ht_anames_mc 11;;

let ht_ck_entry = new_definition
 `ht_ck_entry pc stack ra arr a bs tbl ctx buf k nt nm nth s <=>
    bytes_loaded s (word pc) ht_acheck_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read R15 s = arr /\ read RBX s = ctx /\ read R13 s = buf /\ read RCX s = word k /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word nth /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let ht_ck_push = new_definition
 `ht_ck_push stack = MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_ck_branch = new_definition
 `ht_ck_branch = MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_CK_OPEN = prove
 (`!pc stack ra arr a bs tbl ctx buf k nt nm nth.
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(word pc,2304);(a,LENGTH bs);(tbl,512);(ctx,480)] ==>
    ensures x86
     (\s. ht_ck_entry pc stack ra arr a bs tbl ctx buf k nt nm nth s)
     (\s. ht_aj_entry (pc+339) (word_sub stack (word 8)) (word(pc+5))
           arr a bs tbl ctx buf k nt nm nth s)
     (ht_ck_push stack)`,
  REWRITE_TAC[ALL;ht_ck_push;ht_ck_entry;ht_aj_entry;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ACHECK_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_CK_PAYLOAD_BYTES) THEN ASM_REWRITE_TAC[]);;

let HT_CK_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_acheck_mc /\ read RIP s = word(pc+5) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_ck_branch`,
  REWRITE_TAC[ht_ck_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_ACHECK_EXEC (1--3));;

let HT_CK_GO = prove
 (`!pc stack. ensures x86
     (\s. bytes_loaded s (word pc) ht_acheck_mc /\ read RIP s = word(pc+5) /\ read RSP s = stack /\
          read RAX s = word 1)
     (\s. read RIP s = word(pc+11) /\ read RSP s = stack)
     ht_ck_branch`,
  REWRITE_TAC[ht_ck_branch;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_ACHECK_EXEC [1;2]);;
