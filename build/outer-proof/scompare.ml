(* Preserve the two scan ranges and load both projection IDs. *)
needs "../outer-proof/ssite.ml";;
needs "../outer-proof/action.ml";;
needs "../outer-proof/unique_loop.ml";;

let ht_scompare_mc = define_assert_from_elf "ht_scompare_mc" "../scompare.o"
 ([0x41;0x51;0x41;0x52;0x41;0x53;0x41;0x56;0x41;0x57;0x55;0x49;
   0x8b;0x01;0x4d;0x8b;0x12;0x49;0x89;0xc1;0x48;0x85;0xed;0x74;
   0x06;0x4d;0x89;0xd1;0x49;0x89;0xc2;0x4c;0x8b;0x5b;0x78;0x48;
   0x8b;0x83;0x00;0x01;0x00;0x00;0x47;0x8b;0x4c;0xcb;0x04;0x47;
   0x8b;0x54;0xd3;0x04;0x46;0x8b;0x0c;0x88;0x46;0x8b;0x14;0x90;
   0xe8;0x0c;0x00;0x00;0x00;0x5d;0x41;0x5f;0x41;0x5e;0x41;0x5b;
   0x41;0x5a;0x41;0x59;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_smatch_mc))));;

let ht_scompare_head = define_word_list "ht_scompare_head"
  (mk_list(fst(chop_list 77 (dest_list(rhs(concl ht_scompare_mc)))),`:byte`));;

let HT_SCOMPARE_EXEC = X86_MK_EXEC_RULE ht_scompare_head;;

let ht_sc_cursors = new_definition
 `ht_sc_cursors a b x y start rev s <=>
    read R9 s = a /\ read R10 s = b /\ read R11 s = x /\
    read R14 s = y /\ read R15 s = start /\ read RBP s = rev`;;

let ht_sc_saved = new_definition
 `ht_sc_saved stack a b x y start rev s <=>
    read (memory :> bytes64 (word_sub stack (word 8))) s = a /\
    read (memory :> bytes64 (word_sub stack (word 16))) s = b /\
    read (memory :> bytes64 (word_sub stack (word 24))) s = x /\
    read (memory :> bytes64 (word_sub stack (word 32))) s = y /\
    read (memory :> bytes64 (word_sub stack (word 40))) s = start /\
    read (memory :> bytes64 (word_sub stack (word 48))) s = rev`;;

let ht_sc_push_frame = new_definition
 `ht_sc_push_frame stack =
    MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32));
               memory :> bytes64 (word_sub stack (word 40));
               memory :> bytes64 (word_sub stack (word 48))]`;;

let ht_sc_push_spec =
 `!pc stack a b x y start rev.
    nonoverlapping (word pc,77) (word_sub stack (word 48),48) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scompare_head /\ read RIP s = word pc /\
          read RSP s = stack /\ ht_sc_cursors a b x y start rev s)
     (\s. read RIP s = word(pc+11) /\ read RSP s = word_sub stack (word 48) /\
          ht_sc_cursors a b x y start rev s /\ ht_sc_saved stack a b x y start rev s)
     (ht_sc_push_frame stack)`;;

let ht_sc_pop_frame = new_definition
 `ht_sc_pop_frame = MAYCHANGE [RIP;RSP;R9;R10;R11;R14;R15;RBP] ,, MAYCHANGE [events]`;;

let ht_sc_pop_spec =
 `!pc stack a b x y start rev ra r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scompare_head /\ read RIP s = word(pc+65) /\
          read RSP s = word_sub stack (word 48) /\ read RAX s = r /\
          read (memory :> bytes64 stack) s = ra /\ ht_sc_saved stack a b x y start rev s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_sc_cursors a b x y start rev s /\ read RAX s = r)
     ht_sc_pop_frame`;;

let ht_sc_adjust = map WORD_RULE
   [`word_sub (word_sub (s:int64) (word 8)) (word 8) = word_sub s (word 16)`;
    `word_sub (word_sub (s:int64) (word 16)) (word 8) = word_sub s (word 24)`;
    `word_sub (word_sub (s:int64) (word 24)) (word 8) = word_sub s (word 32)`;
    `word_sub (word_sub (s:int64) (word 32)) (word 8) = word_sub s (word 40)`;
    `word_sub (word_sub (s:int64) (word 40)) (word 8) = word_sub s (word 48)`;
    `word_sub (word_sub (s:int64) (word 48)) (word 8) = word_sub s (word 56)`;
    `word_add (word_sub (s:int64) (word 8)) (word 8) = s`;
    `word_add (word_sub (s:int64) (word 16)) (word 8) = word_sub s (word 8)`;
    `word_add (word_sub (s:int64) (word 24)) (word 8) = word_sub s (word 16)`;
    `word_add (word_sub (s:int64) (word 32)) (word 8) = word_sub s (word 24)`;
    `word_add (word_sub (s:int64) (word 40)) (word 8) = word_sub s (word 32)`;
    `word_add (word_sub (s:int64) (word 48)) (word 8) = word_sub s (word 40)`;
    `word_add (word_sub (s:int64) (word 56)) (word 8) = word_sub s (word 48)`];;

let HT_SC_PUSH = prove
 (ht_sc_push_spec,
  REWRITE_TAC[ht_sc_push_frame;ht_sc_saved;ht_sc_cursors] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun i -> X86_STEPS_TAC HT_SCOMPARE_EXEC [i] THEN
    RULE_ASSUM_TAC (REWRITE_RULE ht_sc_adjust)) (1--6) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SC_POP = prove
 (ht_sc_pop_spec,
  REWRITE_TAC[ht_sc_pop_frame;ht_sc_saved;ht_sc_cursors] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun i -> X86_STEPS_TAC HT_SCOMPARE_EXEC [i] THEN
    RULE_ASSUM_TAC (REWRITE_RULE ht_sc_adjust)) (1--7) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_sc_read_frame = new_definition
 `ht_sc_read_frame =
   MAYCHANGE [RIP;R9;R10;R11;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_sc_read_spec =
 `!pc ctx slots cache a b rev i j x y u v.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scompare_head /\ read RIP s = word(pc+11) /\
          read RBX s = ctx /\ read RBP s = rev /\ read R9 s = a /\ read R10 s = b /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
          read (memory :> bytes64 a) s = i /\ read (memory :> bytes64 b) s = j /\
          read (memory :> bytes32 (word_add slots (word(8 * val i + 4)))) s = x /\
          read (memory :> bytes32 (word_add slots (word(8 * val j + 4)))) s = y /\
          read (memory :> bytes32 (word_add cache (word(4 * val(word_zx x:int64))))) s = u /\
          read (memory :> bytes32 (word_add cache (word(4 * val(word_zx y:int64))))) s = v)
     (\s. read RIP s = word(pc+60) /\
          read R9 s = (if rev = word 0 then word_zx u else word_zx v) /\
          read R10 s = (if rev = word 0 then word_zx v else word_zx u))
     ht_sc_read_frame`;;

let ht_sc_call_frame = new_definition
 `ht_sc_call_frame stack =
   MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
   MAYCHANGE [memory :> bytes64 (word_sub stack (word 56))]`;;

let ht_sc_call_spec =
 `!pc stack.
    nonoverlapping (word pc,77) (word_sub stack (word 56),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scompare_head /\ read RIP s = word(pc+60) /\
          read RSP s = word_sub stack (word 48))
     (\s. read RIP s = word(pc+77) /\ read RSP s = word_sub stack (word 56) /\
          read (memory :> bytes64 (word_sub stack (word 56))) s = word(pc+65))
     (ht_sc_call_frame stack)`;;

let HT_SC_READ = prove
 (ht_sc_read_spec,
  REWRITE_TAC[ht_sc_read_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_SCOMPARE_EXEC (1--4) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN ASM_CASES_TAC `rev:int64 = word 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SCOMPARE_EXEC [5] THENL
   [X86_STEPS_TAC HT_SCOMPARE_EXEC (6--11);X86_STEPS_TAC HT_SCOMPARE_EXEC (6--13)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_SC_CALL = prove
 (ht_sc_call_spec,
  REWRITE_TAC[ht_sc_call_frame] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCOMPARE_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_sc_adjust) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;
