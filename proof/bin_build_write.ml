(* Finish a fresh row. Applications union the child summaries. The
   abstraction case intersects the body summary with a bound on the
   possible sources of free variables in the result. *)
needs "../../proof/bin_build_pop.ml";;

let ht_bb_write = new_definition
 `ht_bb_write nodes nt z =
    ht_bb_regs ,, MAYCHANGE [memory :> bytes32 (ht_bin_index nt z)] ,,
    MAYCHANGE [memory :> bytes (ht_bin_slot nodes z 0,16)]`;;

let ht_bb_written = new_definition
 `ht_bb_written h x = if bit 29 (h:int32) then ht_seek_mark x else word_or x (word 1610612736)`;;

let ht_bb_flags = new_definition
 `ht_bb_flags h fx fy fp bt =
    if bit 29 (h:int32) then word_and fy (word_or fp bt) else word_or fy fx:int64`;;

let HT_BB_WRITE = prove
 (`!pc nodes nt ctx i (h:int32) x y z k used fx fy fp bt.
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_bin_build_mc);(ht_bin_slot nodes x 8,8);(ht_bin_slot nodes y 8,8);
       (ht_bin_slot nodes i 8,8);(word_add ctx (word 8),8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+306) /\
          read RDI s = nodes /\ read RSI s = nt /\ read RDX s = ctx /\ read R10 s = used /\
          read RCX s = word_zx i /\ read R11 s = word_zx h /\ read R12 s = word_zx x /\
          read RAX s = word_zx y /\ read R13 s = word_zx z /\
          read (memory :> bytes32 (ht_bin_index nt i)) s = k /\
          read (memory :> bytes64 (ht_bin_slot nodes x 8)) s = fx /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = fp /\
          read (memory :> bytes64 (word_add ctx (word 8))) s = bt)
     (\s. read RIP s = word(pc+211) /\ read R10 s = used /\ read RAX s = word_zx z /\
          ht_bin_node nodes nt z (ht_bb_written h x) y k (ht_bb_flags h fx fy fp bt) s)
     (ht_bb_write nodes nt z)`,
  REWRITE_TAC[ht_bb_write;ht_bb_written;ht_bb_flags;ht_bin_node;ht_seek_mark] THEN
  ht_bb_start THEN ht_bb_steps (1--3) THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_bb_steps (4--9) THEN RULE_ASSUM_TAC (REWRITE_RULE (HT_BB_CLOSE::ht_seek_rules)) THEN
  ht_seek_split `bit 29 (h:int32)` THENL
   [ht_bb_steps (10--19);
    ht_bb_steps [10] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN ht_bb_steps (11--17)] THEN
  ht_bb_finish);;
