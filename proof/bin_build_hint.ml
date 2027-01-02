(* The bits are instructions from the producer, never assertions.
   Cursor checks precede loads. Both encodings with bit 1 set ask
   for a reference whose type and match are checked separately. *)
needs "../../proof/bin_build_visit.ml";;

let HT_BB_CMP = prove
 (`!x y:int64. (&(val x) - &(val y):int = &(val(word_sub x y)) <=> ~(val x < val y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;DIMINDEX_64;GSYM INT_OF_NUM_LT] THEN
  COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;

let HT_BB_BUFFER = prove
 (`!pc ctl i u used left bits.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+54) /\
          read R8 s = ctl /\ read RCX s = i /\ read R12 s = u /\ read R10 s = used /\
          read (memory :> bytes32 (word_add ctl (word 48))) s = left /\
          read (memory :> bytes64 (word_add ctl (word 40))) s = bits)
     (\s. read RCX s = i /\ read R12 s = u /\ read R10 s = used /\
          (if left = word 0 then read RIP s = word(pc+575)
           else read RIP s = word(pc+71) /\ read R11 s = word_zx left /\ read RAX s = bits))
     ht_bb_regs`,
  ht_bb_start THEN ht_bb_steps (1--3) THEN ht_seek_split `left:int32 = word 0` THENL
   [ALL_TAC;ht_bb_steps [4]] THEN ht_bb_finish);;

let ht_bb_cursor_frame = new_definition
 `ht_bb_cursor_frame ctl k = ht_bb_regs ,, MAYCHANGE [memory :> bytes64 (word_add ctl (word k))]`;;

let HT_BB_REFILL = prove
 (`!pc ctl i u used ptr lim bits.
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 24),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+575) /\
          read R8 s = ctl /\ read RCX s = i /\ read R12 s = u /\ read R10 s = used /\
          read (memory :> bytes64 (word_add ctl (word 24))) s = ptr /\
          read (memory :> bytes64 (word_add ctl (word 32))) s = lim /\
          (val ptr < val lim ==> read (memory :> bytes64 ptr) s = bits))
     (\s. read RCX s = i /\ read R12 s = u /\ read R10 s = used /\
          (if val ptr < val lim then
             read RIP s = word(pc+71) /\ read R11 s = word 32 /\ read RAX s = bits /\
             read (memory :> bytes64 (word_add ctl (word 24))) s = word_add ptr (word 8)
           else read RIP s = word(pc+673)))
     (ht_bb_cursor_frame ctl 24)`,
  REWRITE_TAC[ht_bb_cursor_frame] THEN ht_bb_start THEN ht_bb_steps (1--3) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_BB_CMP]) THEN
  ht_seek_split `val(ptr:int64) < val(lim:int64)` THENL
   [ht_bb_steps (4--8);ALL_TAC] THEN ht_bb_finish);;

let HT_BB_BIT = prove
 (`!w:int64. (word_and (word (val w MOD 256):byte) (word 2) = word 0 <=> ~bit 1 w)`,
  GEN_TAC THEN
  REWRITE_TAC[(REWRITE_RULE[DIMINDEX_8;ARITH] (INST_TYPE [`:8`,`:N`] WORD_MOD_SIZE));GSYM word_zx] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `2 = 2 EXP 1`] THEN REWRITE_TAC[WORD_AND_POW2;BIT_WORD_ZX;DIMINDEX_8;ARITH;bitval] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_bb_hint_frame = new_definition
 `ht_bb_hint_frame ctl = ht_bb_regs ,,
     MAYCHANGE [memory :> bytes32 (word_add ctl (word 48))] ,,
     MAYCHANGE [memory :> bytes64 (word_add ctl (word 40))]`;;

let HT_BB_HINT = prove
 (`!pc ctl i u used (left:int32) bits.
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 48),4) /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 40),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+71) /\
          read R8 s = ctl /\ read RCX s = i /\ read R12 s = u /\ read R10 s = used /\
          read R11 s = word_zx left /\ read RAX s = bits)
     (\s. read RCX s = i /\ read R12 s = u /\ read R10 s = used /\ read RAX s = bits /\
          read (memory :> bytes32 (word_add ctl (word 48))) s = word_sub left (word 1) /\
          read (memory :> bytes64 (word_add ctl (word 40))) s = word_ushr bits 2 /\
          read RIP s = word(pc+(if bit 1 bits then 607 else 97)))
     (ht_bb_hint_frame ctl)`,
  REWRITE_TAC[ht_bb_hint_frame] THEN ht_bb_start THEN ht_bb_steps (1--7) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_BB_BIT]) THEN
  ht_seek_split `bit 1 (bits:int64)` THEN ht_bb_finish THEN ASM_REWRITE_TAC[HT_BB_BIT]);;
