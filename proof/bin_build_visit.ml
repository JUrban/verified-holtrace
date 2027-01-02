(* An unchanged subterm can be returned immediately. A variable with
   no current value must be fixed by matching it against itself before
   any later request can bind it to a different term. *)
needs "../../proof/bin_build_code.ml";;

let HT_BB_VISIT = prove
 (`!pc nodes ctx i mask f used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+17) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read RCX s = word_zx i /\ read R10 s = used /\
          read (memory :> bytes64 ctx) s = mask /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = f)
     (\s. read R10 s = used /\ read RCX s = word_zx i /\
          (if word_and f mask = word 0 then read RIP s = word(pc+211) /\ read RAX s = word_zx i
           else read RIP s = word(pc+37) /\ read RAX s = word_shl (word_zx i) 4))
     ht_bb_regs`,
  ht_bb_start THEN ht_bb_steps [1;2] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_bb_steps (3--5) THEN ht_seek_split `word_and (f:int64) mask = word 0` THENL
   [ht_bb_steps [6];ALL_TAC] THEN ht_bb_finish);;

let HT_BB_ACTIVE = prove
 (`!pc nodes i u used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+37) /\
          read RDI s = nodes /\ read RCX s = word_zx i /\ read R10 s = used /\
          read RAX s = word_shl (word_zx i) 4 /\
          read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = u)
     (\s. read R10 s = used /\ read RCX s = word_zx i /\ read R12 s = word_zx u /\
          read RIP s = word(pc+(if val u < 1610612736 then 537 else 54)))
     ht_bb_regs`,
  ht_bb_start THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_bb_steps (1--3) THEN ht_seek_split `val(u:int32) < 1610612736` THEN ht_bb_finish);;

let HT_BB_VAR = prove
 (`!pc ctx i (u:int32) st stamp value used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+537) /\
          read RDX s = ctx /\ read R10 s = used /\ read R12 s = word_zx u /\ read RCX s = word_zx i /\
          read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
          read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = stamp /\
          read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = value)
     (\s. read R10 s = used /\ read RCX s = word_zx i /\
          (if word_ushr u 29 = word 1 then
             if stamp = st then read RIP s = word(pc+211) /\ read RAX s = word_zx value
             else read RIP s = word(pc+660) /\ read RAX s = word_zx i
           else read RIP s = word(pc+673)))
     ht_bb_regs`,
  ht_bb_start THEN ht_bb_steps (1--3) THEN
  ht_seek_split `word_ushr (u:int32) 29 = word 1` THENL [ALL_TAC;ht_bb_finish] THEN
  ht_bb_steps (4--6) THEN ht_seek_split `(stamp:int32) = st` THEN ht_bb_steps [7;8] THEN
  ht_bb_finish);;

let HT_BB_PACK = prove
 (`!i j:int32. word_or (word_zx j) (word_shl (word_zx i) 32):int64 = word_join i j`,
  CONV_TAC WORD_BLAST);;

let ht_bb_depth_frame = new_definition
 `ht_bb_depth_frame ctl = ht_bb_regs ,, MAYCHANGE [memory :> bytes32 (word_add ctl (word 52))]`;;

let HT_BB_REQUEST = prove
 (`!pc ctl (i:int32) (j:int32) used.
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 52),4)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+660) /\
          read R8 s = ctl /\ read RCX s = word_zx i /\ read RAX s = word_zx j /\ read R10 s = used)
     (\s. read RIP s = word(pc+675) /\ read RAX s = word_join i j /\
          read (memory :> bytes32 (word_add ctl (word 52))) s = word_zx used)
     (ht_bb_depth_frame ctl)`,
  REWRITE_TAC[ht_bb_depth_frame] THEN ht_bb_start THEN ht_bb_steps (1--4) THEN
  ht_bb_finish THEN REWRITE_TAC[HT_BB_PACK]);;
