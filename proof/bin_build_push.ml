(* The high bits of a work frame select the destination interval,
   record a completed left child and distinguish an abstraction. *)
needs "../../proof/bin_build_reference.ml";;

let ht_bb_tag = new_definition
 `ht_bb_tag (i:int32) (bits:int64) = word_or (word_shl (word_zx bits) 31) i`;;

let ht_bb_ready = new_definition
 `ht_bb_ready (h:int32) = word_or h (word 1073741824)`;;

let ht_bb_close = new_definition
 `ht_bb_close (h:int32) = word_or h (word 1610612736)`;;

let HT_BB_ROOM = prove
 (`!pc (i:int32) (u:int32) used bits.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+97) /\
          read RAX s = bits /\ read RCX s = word_zx i /\ read R12 s = word_zx u /\ read R10 s = used)
     (\s. read RCX s = word_zx i /\ read R12 s = word_zx u /\ read R10 s = used /\
          (if val used < 134217728 then
             read RIP s = word(pc+(if bit 31 u then 455 else 124)) /\ read RAX s = word_zx (ht_bb_tag i bits)
           else read RIP s = word(pc+673)))
     ht_bb_regs`,
  REWRITE_TAC[ht_bb_tag] THEN ht_bb_start THEN ht_bb_steps [1;2] THEN
  ht_seek_split `val(used:int64) < 134217728` THENL
   [ht_bb_steps (3--6) THEN ht_seek_split `bit 31 (u:int32)`;ALL_TAC] THEN ht_bb_finish);;

let ht_bb_push = new_definition
 `ht_bb_push work used =
    ht_bb_regs ,, MAYCHANGE [memory :> bytes (ht_match_pair work used 0,8)]`;;

let HT_BB_LEFT = prove
 (`!pc nodes ctx work i u (h:int32) used mask flags v.
    ALL (\a. nonoverlapping a (ht_match_pair work used 0,8))
        [(word pc,LENGTH ht_bin_build_mc);(ht_bin_slot nodes i 4,4)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+124) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read R9 s = work /\ read R10 s = used /\
          read RCX s = word_zx i /\ read R12 s = word_zx u /\ read RAX s = word_zx h /\
          read (memory :> bytes64 ctx) s = mask /\
          read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low u) 8)) s = flags /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v)
     (\s. read R10 s = word_add used (word 1) /\
          (if word_and flags mask = word 0 then
             read RIP s = word(pc+17) /\ read RCX s = word_zx v /\
             read (memory :> bytes32 (ht_match_pair work used 0)) s = ht_bb_ready h /\
             read (memory :> bytes32 (ht_match_pair work used 4)) s = ht_seek_low u
           else read RIP s = word(pc+37) /\ read RCX s = word_zx (ht_seek_low u) /\
                read RAX s = word_shl (word_zx (ht_seek_low u)) 4 /\
                read (memory :> bytes32 (ht_match_pair work used 0)) s = h))
     (ht_bb_push work used)`,
  REWRITE_TAC[ht_bb_push;ht_bb_ready;ht_seek_low] THEN ht_bb_start THEN
  ht_bb_steps [1;2] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN ht_bb_steps (3--6) THEN
  ht_seek_split `word_and (flags:int64) mask = word 0` THENL
   [ht_bb_steps (7--13);ht_bb_steps (7--11)] THEN ht_bb_finish);;

let HT_BB_RIGHT = prove
 (`!pc nodes work i (h:int32) (x:int32) used v.
    ALL (\a. nonoverlapping a (ht_match_pair work used 0,8))
        [(word pc,LENGTH ht_bin_build_mc);(ht_bin_slot nodes i 4,4)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+245) /\
          read RDI s = nodes /\ read R9 s = work /\ read R10 s = used /\
          read RCX s = word_zx i /\ read R11 s = word_zx h /\ read RAX s = word_zx x /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v)
     (\s. read R10 s = word_add used (word 1) /\ read RIP s = word(pc+17) /\ read RCX s = word_zx v /\
          read (memory :> bytes32 (ht_match_pair work used 0)) s = ht_bb_ready h /\
          read (memory :> bytes32 (ht_match_pair work used 4)) s = x)
     (ht_bb_push work used)`,
  REWRITE_TAC[ht_bb_push;ht_bb_ready] THEN ht_bb_start THEN ht_bb_steps (1--7) THEN ht_bb_finish);;
