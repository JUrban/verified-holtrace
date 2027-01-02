(* The active set can grow while reading explicit pairs. The final
   nine assignment instructions have the matcher's write footprint. *)
needs "../../proof/bin_pair_code.ml";;

let HT_BP_MASK = prove
 (`!pc nodes ctx i (j:int32) (k:int32) mask fx.
    nonoverlapping (word pc,LENGTH ht_bin_pair_mc) (ctx,8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_pair_mc /\ read RIP s = word(pc+95) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read RCX s = word_zx i /\
          read R8 s = word_zx j /\ read R10 s = word_shl (word_zx i) 4 /\
          read R11 s = word_zx k /\ read (memory :> bytes64 ctx) s = mask /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = fx)
     (\t. read RIP t = word(pc+103) /\ read RDI t = nodes /\ read RDX t = ctx /\
          read RCX t = word_zx i /\ read R8 t = word_zx j /\ read R11 t = word_zx k /\
          read (memory :> bytes64 ctx) t = word_or mask fx)
     (MAYCHANGE [RIP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 ctx])`,
  ht_bp_start THEN ht_bp_steps [1;2] THEN ht_bp_finish);;

let HT_BP_MASK_KEEP = ht_bin_preserve_rule HT_BP_MASK `[(ctx:int64,8)]`;;

let HT_BP_SET = prove
 (`!pc nodes ctx i j k stamp flags bt.
    val i < 134217728 /\ val k < 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_pair_mc) (ctx,1074069568) /\
    nonoverlapping (ht_bin_slot nodes j 8,8) (ctx,1074069568)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_pair_mc /\ read RIP s = word(pc+103) /\
          read RDI s = nodes /\ read RDX s = ctx /\
          read RCX s = word_zx i /\ read R8 s = word_zx j /\ read R11 s = word_zx k /\
          read (memory :> bytes32 (word_add ctx (word 24))) s = stamp /\
          read (memory :> bytes64 (word_add ctx (word 8))) s = bt /\
          read (memory :> bytes64 (ht_bin_slot nodes j 8)) s = flags)
     (\t. read RIP t = word(pc+149) /\
          read (memory :> bytes32 (ht_mm_list ctx k 65600)) t = i /\
          read (memory :> bytes32 (word_add ctx (word 28))) t = word_add k (word 1) /\
          read (memory :> bytes32 (ht_mm_slot ctx i 0)) t = stamp /\
          read (memory :> bytes32 (ht_mm_slot ctx i 4)) t = j /\
          read (memory :> bytes64 (word_add ctx (word 8))) t = word_or bt flags)
     (ht_mm_set_frame ctx i k)`,
  REWRITE_TAC[ht_mm_set_frame] THEN ht_bp_start THEN ht_mm_bounds THEN
  ht_bp_steps (1--9) THEN ht_bp_finish);;

let HT_BP_BACK = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_pair_mc /\ read RIP s = word(pc+149) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ read RAX t = word 1)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_bp_start THEN ht_bp_steps [1;2] THEN ht_bp_finish);;

let HT_BP_BACK_KEEP = ht_bin_preserve_rule HT_BP_BACK `[]:(int64#num)list`;;
