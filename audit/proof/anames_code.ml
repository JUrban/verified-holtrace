(* The comparison and scan share one stack word. The final index
   check is a tail call. R8 carries the parameter type until then. *)
needs "../../proof/apins.ml";;
needs "../../proof/opfresh.ml";;
needs "../../proof/subset_names.ml";;

let ht_anames_mc = define_assert_from_elf "ht_anames_mc" "../anames.o"
 ([0x4d;0x89;0xd8;0x49;0x8d;0x75;0x10;0x48;0x8b;0x93;0x78;0x01;
   0x00;0x00;0x48;0x8b;0x8b;0x80;0x01;0x00;0x00;0xe8;0xb0;0x00;
   0x00;0x00;0x48;0x85;0xc0;0x74;0x20;0x49;0x8b;0x7d;0x00;0x49;
   0x8b;0x75;0x08;0x48;0x8b;0x93;0xc8;0x01;0x00;0x00;0x48;0x8b;
   0x8b;0xd0;0x01;0x00;0x00;0xe8;0xd6;0x00;0x00;0x00;0x48;0x85;
   0xc0;0x75;0x01;0xc3;0x4d;0x89;0xc3;0x48;0x8b;0x93;0xd0;0x01;
   0x00;0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_opindex_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_apins_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_opfresh_mc))));;

let HT_ANAMES_EXEC = X86_MK_EXEC_RULE ht_anames_mc;;

let HT_NM_INDEX_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_anames_mc ht_opindex_mc 74;;
let HT_NM_PINS_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_anames_mc ht_apins_mc 202;;
let HT_NM_FRESH_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_anames_mc ht_opfresh_mc 272;;

let ht_nm_call = new_definition
 `ht_nm_call stack =
    MAYCHANGE [RIP;RSP;RDI;RSI;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_nm_gate = new_definition
 `ht_nm_gate =
    MAYCHANGE [RIP;RSP;RDX;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_NM_OPEN = prove
 (`!pc stack ctx buf id pin n. nonoverlapping (word pc,328) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anames_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read RBX s = ctx /\ read R13 s = buf /\ read R11 s = id /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = word n)
     (\s. read RIP s = word(pc+202) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+26) /\
          read R8 s = id /\ read RSI s = word_add buf (word 16) /\ read RDX s = pin /\ read RCX s = word n)
     (ht_nm_call stack)`,
  REWRITE_TAC[ht_nm_call;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ANAMES_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_NM_SCAN = prove
 (`!pc stack ctx buf id ptr len p m. nonoverlapping (word pc,328) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anames_mc /\ read RIP s = word(pc+26) /\ read RSP s = stack /\
          read RBX s = ctx /\ read R13 s = buf /\ read R8 s = id /\ read RAX s = word 1 /\
          read (memory :> bytes64 buf) s = ptr /\
          read (memory :> bytes64 (word_add buf (word 8))) s = word len /\
          read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word m)
     (\s. read RIP s = word(pc+272) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+58) /\
          read R8 s = id /\ read RDI s = ptr /\ read RSI s = word len /\ read RDX s = p /\ read RCX s = word m)
     (ht_nm_call stack)`,
  REWRITE_TAC[ht_nm_call;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ANAMES_EXEC (1--7) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0]);;

let HT_NM_INDEX = prove
 (`!pc stack ctx id ptr len m z. ~(z:int64 = word 0) ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_anames_mc /\ read RIP s = word(pc+58) /\ read RSP s = stack /\
          read RBX s = ctx /\ read R8 s = id /\ read RAX s = z /\
          read RDI s = ptr /\ read RSI s = word len /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word m)
     (\s. read RIP s = word(pc+74) /\ read RSP s = stack /\ read R11 s = id /\
          read RDI s = ptr /\ read RSI s = word len /\ read RDX s = word m)
     ht_nm_gate`,
  REWRITE_TAC[ht_nm_gate;SOME_FLAGS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ANAMES_EXEC [1] THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(z:int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_ANAMES_EXEC (2--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_NM_REJECT = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_anames_mc /\
          (read RIP s = word(pc+26) \/ read RIP s = word(pc+58)) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_nm_gate`,
  REWRITE_TAC[ht_nm_gate;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN FIRST_X_ASSUM (DISJ_CASES_TAC o check(is_disj o concl)) THEN
  X86_STEPS_TAC HT_ANAMES_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
