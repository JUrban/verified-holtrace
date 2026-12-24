(* The argument spine is an interned chain of arrows ending in Bool.
   Seal checks the predicate against its parameters, then each domain
   must be found in the predicate by the occurrence search. *)
needs "../../proof/aseal.ml";;
needs "../../proof/mention.ml";;

let ht_acover_mc = define_assert_from_elf "ht_acover_mc" "../acover.o"
 ([0x41;0x54;0x41;0x50;0x56;0x57;0x49;0x89;0xcc;0xe8;0xe4;0x00;
   0x00;0x00;0xeb;0x26;0x4c;0x89;0xd2;0x48;0xc1;0xea;0x1f;0x81;
   0xe2;0xff;0xff;0xff;0x7f;0x4d;0x89;0xd4;0x41;0x81;0xe4;0xff;
   0xff;0xff;0x7f;0x48;0x8b;0x74;0x24;0x08;0x4c;0x8b;0x44;0x24;
   0x10;0xe8;0x23;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x17;0x48;
   0x8b;0x3c;0x24;0x4d;0x89;0xe2;0x49;0xff;0xca;0x49;0xc1;0xe2;
   0x04;0x4e;0x8b;0x14;0x17;0x4d;0x85;0xd2;0x78;0xbe;0x48;0x83;
   0xc4;0x18;0x41;0x5c;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_mention_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_seal_mc))));;

let HT_ACOVER_EXEC = X86_MK_EXEC_RULE ht_acover_mc;;
let HT_AC_MN_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_acover_mc ht_mention_mc 89;;
let HT_AC_SEAL_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_acover_mc ht_seal_mc 242;;

let ht_ac_saved = new_definition
 `ht_ac_saved base tb mb tm len ra s <=>
    read (memory :> bytes64 (word_add base (word 8))) s = tb /\
    read (memory :> bytes64 (word_add base (word 16))) s = mb /\
    read (memory :> bytes64 (word_add base (word 24))) s = tm /\
    read (memory :> bytes64 (word_add base (word 32))) s = len /\
    read (memory :> bytes64 (word_add base (word 40))) s = ra`;;

let ht_ac_open = new_definition
 `ht_ac_open base =
    MAYCHANGE [RIP;RSP;R12] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes(base,40)]`;;

let ht_ac_call = new_definition
 `ht_ac_call base = MAYCHANGE [RIP;RSP;RDI;RSI;RDX;R8;R10;R12] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 base]`;;

let ht_ac_jump = new_definition
 `ht_ac_jump = MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_ac_finish = new_definition
 `ht_ac_finish = MAYCHANGE [RIP;RSP;R12] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_ac_open_spec =
 `!pc base ra nb tb mb tm len i. nonoverlapping (word pc,659) (base,40) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_acover_mc /\ read RIP s = word pc /\
          read RSP s = word_add base (word 40) /\
          read (memory :> bytes64 (word_add base (word 40))) s = ra /\
          read RDI s = tb /\ read RSI s = mb /\ read RDX s = nb /\
          read RCX s = i /\ read R8 s = tm /\ read R12 s = len)
     (\s. ht_ac_saved base tb mb tm len ra s /\
          read RIP s = word(pc+242) /\ read RSP s = base /\
          read (memory :> bytes64 base) s = word(pc+14) /\
          read RDI s = tb /\ read RSI s = mb /\ read RDX s = nb /\
          read RCX s = i /\ read R8 s = tm /\ read R12 s = i)
     (ht_ac_open base)`;;

let ht_ac_offsets = map (fun i ->
  WORD_RULE(subst [mk_small_numeral i,`n:num`;mk_small_numeral(i-8),`m:num`]
    `word_sub (word_add x (word n)) (word 8):int64 = word_add x (word m)`)) [40;32;24;16;8];;

let HT_AC_OPEN = prove
 (ht_ac_open_spec,
  REWRITE_TAC[ht_ac_open;ht_ac_saved] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun n -> X86_STEPS_TAC HT_ACOVER_EXEC [n] THEN
    RULE_ASSUM_TAC (REWRITE_RULE (WORD_ADD_0::ht_ac_offsets))) (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_AC_JOIN = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_acover_mc /\ read RIP s = word(pc+14))
     (\s. read RIP s = word(pc+54)) ht_ac_jump`,
  REWRITE_TAC[ht_ac_jump;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_ACOVER_EXEC [1]);;

let HT_AC_BAD = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_acover_mc /\ read RIP s = word(pc+54) /\
          read RAX s = word 0)
     (\s. read RIP s = word(pc+82)) ht_ac_jump`,
  REWRITE_TAC[ht_ac_jump;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_ACOVER_EXEC [1;2]);;

let HT_AC_END = prove
 (`!pc base tb i w. ~(ival w < &0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_acover_mc /\ read RIP s = word(pc+54) /\
          read RSP s = word_add base (word 8) /\ read RAX s = word 1 /\ read R12 s = i /\
          read (memory :> bytes64 (word_add base (word 8))) s = tb /\
          read (memory :> bytes64 (ht_key_addr tb i)) s = w)
     (\s. read RIP s = word(pc+82) /\ read RSP s = word_add base (word 8) /\ read RAX s = word 1)
     (ht_ac_call base)`,
  REWRITE_TAC[ht_ac_call;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ACOVER_EXEC (1--8) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(ival (w:int64) < &0)`]) THEN
  X86_STEPS_TAC HT_ACOVER_EXEC [9] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_ac_call_spec =
 `!pc base tb mb tm i w. ival w < &0 /\ nonoverlapping (word pc,659) (base,8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_acover_mc /\ read RIP s = word(pc+54) /\
          read RSP s = word_add base (word 8) /\ read RAX s = word 1 /\ read R12 s = i /\
          read (memory :> bytes64 (word_add base (word 8))) s = tb /\
          read (memory :> bytes64 (word_add base (word 16))) s = mb /\
          read (memory :> bytes64 (word_add base (word 24))) s = tm /\
          read (memory :> bytes64 (ht_key_addr tb i)) s = w)
     (\s. read RIP s = word(pc+89) /\ read RSP s = base /\
          read (memory :> bytes64 base) s = word(pc+54) /\
          read RDI s = tb /\ read RSI s = mb /\ read RDX s = ht_hi31 w /\
          read R8 s = tm /\ read R12 s = ht_lo31 w)
     (ht_ac_call base)`;;

let HT_AC_CALL = prove
 (ht_ac_call_spec,
  REWRITE_TAC[ht_ac_call;SOME_FLAGS;ht_key_addr;ht_lo31;ht_hi31] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_ACOVER_EXEC (1--8) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ival (w:int64) < &0`]) THEN
  X86_STEPS_TAC HT_ACOVER_EXEC (9--14) THEN
  X86_STEPS_TAC HT_ACOVER_EXEC (15--17) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y = x`]);;

let HT_AC_RETURN = prove
 (`!pc base len ra flag.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_acover_mc /\ read RIP s = word(pc+82) /\
          read RSP s = word_add base (word 8) /\ read RAX s = flag /\
          read (memory :> bytes64 (word_add base (word 32))) s = len /\
          read (memory :> bytes64 (word_add base (word 40))) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add base (word 48) /\
          read R12 s = len /\ read RAX s = flag) ht_ac_finish`,
  REWRITE_TAC[ht_ac_finish;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_ACOVER_EXEC (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
