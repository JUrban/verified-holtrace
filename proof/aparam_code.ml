(* Save the predicate slot and the representation slot across
   interning. Pass the new ID through the coverage check on the stack. *)
needs "../../proof/apcheck.ml";;

let ht_aparam_mc = define_assert_from_elf "ht_aparam_mc" "../aparam.o"
 ([0x41;0x56;0x55;0x48;0x89;0xfd;0xe8;0xc2;0x02;0x00;0x00;0x48;
   0x85;0xc0;0x74;0x0c;0x48;0x8b;0x2c;0x24;0x50;0xe8;0x06;0x00;
   0x00;0x00;0x41;0x5b;0x5d;0x41;0x5e;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_apcheck_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_avector_mc))));;

let HT_APARAM_EXEC = X86_MK_EXEC_RULE ht_aparam_mc;;
let HT_PA_CHECK_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_aparam_mc ht_apcheck_mc 32;;
let HT_PA_VECTOR_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_aparam_mc ht_avector_mc 717;;

let ht_pa_push = new_definition
 `ht_pa_push stack = MAYCHANGE [RIP;RSP;RBP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24))]`;;

let ht_pa_next = new_definition
 `ht_pa_next stack = MAYCHANGE [RIP;RSP;RBP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32))]`;;

let ht_pa_return = new_definition
 `ht_pa_return = MAYCHANGE [RIP;RSP;RBP;R14;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_pa_offsets =
 [WORD_RULE `word_sub (word_sub (x:int64) (word a)) (word b) = word_sub x (word(a+b))`;
  ARITH_RULE `8+8=16 /\ 8+16=24 /\ 16+8=24 /\ 16+16=32 /\ 24+8=32`;
  WORD_RULE `word_add (word_sub (x:int64) (word 24)) (word 8) = word_sub x (word 16)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 16)) (word 8) = word_sub x (word 8)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 8)) (word 8) = x`];;

let ht_pa_finish =
  RULE_ASSUM_TAC(REWRITE_RULE ht_pa_offsets) THEN ASM_REWRITE_TAC ht_pa_offsets THEN
  TRY MONOTONE_MAYCHANGE_TAC;;

let HT_PA_PUSH = prove
 (`!pc stack j r arr. nonoverlapping (word pc,1129) (word_sub stack (word 24),24) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RBP s = j /\ read R14 s = r /\ read RDI s = arr)
     (\s. read RIP s = word(pc+717) /\ read RSP s = word_sub stack (word 24) /\ read RBP s = arr /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = r /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = j /\
          read (memory :> bytes64 (word_sub stack (word 24))) s = word(pc+11))
     (ht_pa_push stack)`,
  REWRITE_TAC[ht_pa_push] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X86_SIM_TAC HT_APARAM_EXEC (1--4) THEN ht_pa_finish);;

let HT_PA_NEXT = prove
 (`!pc stack j i. nonoverlapping (word pc,1129) (word_sub stack (word 32),16) /\ ~(i = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word(pc+11) /\
          read RSP s = word_sub stack (word 16) /\ read RAX s = i /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = j)
     (\s. read RIP s = word(pc+32) /\ read RSP s = word_sub stack (word 32) /\
          read RBP s = j /\ read RAX s = i /\
          read (memory :> bytes64 (word_sub stack (word 24))) s = i /\
          read (memory :> bytes64 (word_sub stack (word 32))) s = word(pc+26))
     (ht_pa_next stack)`,
  REWRITE_TAC[ht_pa_next;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_APARAM_EXEC [1;2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(i:int64 = word 0)`]) THEN
  X86_STEPS_TAC HT_APARAM_EXEC (3--5) THEN ENSURES_FINAL_STATE_TAC THEN ht_pa_finish);;

let HT_PA_FAIL = prove
 (`!pc stack j r ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word(pc+11) /\
          read RSP s = word_sub stack (word 16) /\ read RAX s = word 0 /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = j /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = r /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RBP s = j /\ read R14 s = r /\ read RAX s = word 0)
     ht_pa_return`,
  REWRITE_TAC[ht_pa_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun k -> X86_STEPS_TAC HT_APARAM_EXEC [k] THEN
    RULE_ASSUM_TAC (REWRITE_RULE ht_pa_offsets)) (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_PA_RETURN = prove
 (`!pc stack j r ra i v.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word(pc+26) /\
          read RSP s = word_sub stack (word 24) /\ read RAX s = v /\
          read (memory :> bytes64 (word_sub stack (word 24))) s = i /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = j /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = r /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RBP s = j /\ read R14 s = r /\ read R11 s = i /\ read RAX s = v)
     ht_pa_return`,
  REWRITE_TAC[ht_pa_return;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun k -> X86_STEPS_TAC HT_APARAM_EXEC [k] THEN
    RULE_ASSUM_TAC (REWRITE_RULE ht_pa_offsets)) (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
