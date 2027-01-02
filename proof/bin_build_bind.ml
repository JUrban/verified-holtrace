(* Charge the binder against the same capture check as the matcher,
   including when the body will turn out to be unchanged. *)
needs "../../proof/bin_build_push.ml";;

let HT_BB_CHECK_PASS = prove
 (`!pc ctx i h u used n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+455) /\
          read RDX s = ctx /\ read R10 s = used /\ read RCX s = i /\ read RAX s = h /\ read R12 s = u /\
          read (memory :> bytes32 (word_add ctx (word 32))) s = n)
     (\s. read R10 s = used /\ read RCX s = i /\ read RAX s = h /\ read R12 s = u /\
          read R11 s = word_zx n /\ read RIP s = word(pc+(if val n < 16384 then 472 else 673)))
     ht_bb_regs`,
  ht_bb_start THEN ht_bb_steps (1--3) THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_mm_cmp 16384]) THEN
  ht_seek_split `val(n:int32) < 16384` THEN ht_bb_finish);;

let ht_bb_pass_frame = new_definition
 `ht_bb_pass_frame ctx n =
    ht_bb_regs ,,
    MAYCHANGE [memory :> bytes32 (ht_mm_list ctx n 64);
               memory :> bytes32 (word_add ctx (word 32))] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 16))]`;;

let HT_BB_PASS = prove
 (`!pc nodes ctx u i h n used flags av.
    val n < 16384 /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (ctx,1074069568) /\
    nonoverlapping (ht_bin_slot nodes (ht_seek_low u) 8,8) (ctx,1074069568)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+472) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read R10 s = used /\ read R12 s = word_zx u /\
          read RCX s = i /\ read RAX s = h /\ read R11 s = word_zx n /\
          read (memory :> bytes64 (word_add ctx (word 16))) s = av /\
          read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low u) 8)) s = flags)
     (\s. read RIP s = word(pc+507) /\ read R10 s = used /\ read RCX s = i /\ read RAX s = h /\
          read R12 s = word_zx (ht_seek_low u) /\
          read (memory :> bytes32 (ht_mm_list ctx n 64)) s = ht_seek_low u /\
          read (memory :> bytes32 (word_add ctx (word 32))) s = word_add n (word 1) /\
          read (memory :> bytes64 (word_add ctx (word 16))) s = word_or av flags)
     (ht_bb_pass_frame ctx n)`,
  REWRITE_TAC[ht_bb_pass_frame;ht_seek_low] THEN ht_bb_start THEN ht_mm_bounds THEN
  ht_bb_steps (1--5) THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_bb_steps (6--8) THEN ht_bb_finish);;
let HT_BB_BODY = prove
 (`!pc nodes work i (h:int32) (x:int32) used v.
    ALL (\a. nonoverlapping a (ht_match_pair work used 0,8))
        [(word pc,LENGTH ht_bin_build_mc);(ht_bin_slot nodes i 4,4)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+507) /\
          read RDI s = nodes /\ read R9 s = work /\ read R10 s = used /\
          read RCX s = word_zx i /\ read RAX s = word_zx h /\ read R12 s = word_zx x /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v)
     (\s. read R10 s = word_add used (word 1) /\ read RIP s = word(pc+17) /\ read RCX s = word_zx v /\
          read (memory :> bytes32 (ht_match_pair work used 0)) s = ht_bb_close h /\
          read (memory :> bytes32 (ht_match_pair work used 4)) s = x)
     (ht_bb_push work used)`,
  REWRITE_TAC[ht_bb_push;ht_bb_close] THEN ht_bb_start THEN ht_bb_steps (1--7) THEN ht_bb_finish);;
