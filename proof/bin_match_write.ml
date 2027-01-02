(* The only two writes to the assignment state. Each append follows
   the corresponding capacity check in bin_match_checks.ml. *)
needs "../../proof/bin_match_checks.ml";;

let ht_mm_set_frame = new_definition
 `ht_mm_set_frame ctx i n =
    ht_match_regs ,,
    MAYCHANGE [memory :> bytes32 (ht_mm_list ctx n 65600);
               memory :> bytes32 (word_add ctx (word 28))] ,,
    MAYCHANGE [memory :> bytes (ht_mm_slot ctx i 0,8)] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 8))]`;;

let ht_mm_pass_frame = new_definition
 `ht_mm_pass_frame ctx n =
    ht_match_regs ,,
    MAYCHANGE [memory :> bytes32 (ht_mm_list ctx n 64);
               memory :> bytes32 (word_add ctx (word 32))] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 16))]`;;

let HT_MM_BOUNDS = prove
 (`(!n:int32. val n < 16384 ==> val(word_zx n:int64) < 16384) /\
   (!n:int32. val n < 65536 ==> val(word_zx n:int64) < 65536) /\
   (!i:int32. val i < 134217728 ==> val(word_zx i:int64) < 134217728)`,
  REWRITE_TAC[HT_BIN_ADDR]);;

let ht_mm_bounds =
  EVERY (map (fun th -> TRY(FIRST_ASSUM (ASSUME_TAC o MATCH_MP th)))
    (CONJUNCTS HT_MM_BOUNDS));;

let ht_match_set_spec =
 `!pc nodes ctx i j n used stamp flags bt.
    val i < 134217728 /\ val n < 65536 /\
    nonoverlapping (word pc,LENGTH ht_bin_match_mc) (ctx,1074069568) /\
    nonoverlapping (ht_bin_slot nodes j 8,8) (ctx,1074069568)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+255) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read R10 s = used /\
          read RCX s = word_zx i /\ read R8 s = word_zx j /\ read R11 s = word_zx n /\
          read (memory :> bytes32 (word_add ctx (word 24))) s = stamp /\
          read (memory :> bytes64 (word_add ctx (word 8))) s = bt /\
          read (memory :> bytes64 (ht_bin_slot nodes j 8)) s = flags)
     (\s. read RIP s = word(pc+167) /\ read R10 s = used /\
          read (memory :> bytes32 (ht_mm_list ctx n 65600)) s = i /\
          read (memory :> bytes32 (word_add ctx (word 28))) s = word_add n (word 1) /\
          read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = stamp /\
          read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = j /\
          read (memory :> bytes64 (word_add ctx (word 8))) s = word_or bt flags)
     (ht_mm_set_frame ctx i n)`;;

let HT_MATCH_SET = prove
 (ht_match_set_spec,
  REWRITE_TAC[ht_mm_set_frame] THEN ht_mm_start THEN ht_mm_bounds THEN
  ht_match_steps (1--10) THEN ht_match_finish);;

let ht_match_pass_spec =
 `!pc nodes ctx u (x:int32) (y:int32) n used flags av.
    val n < 16384 /\
    nonoverlapping (word pc,LENGTH ht_bin_match_mc) (ctx,1074069568) /\
    nonoverlapping (ht_bin_slot nodes (ht_seek_low u) 8,8) (ctx,1074069568)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+335) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read R10 s = used /\ read RAX s = word_zx u /\
          read RCX s = word_zx x /\ read R8 s = word_zx y /\ read R11 s = word_zx n /\
          read (memory :> bytes64 (word_add ctx (word 16))) s = av /\
          read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low u) 8)) s = flags)
     (\s. read RIP s = word(pc+3) /\ read R10 s = used /\
          read RCX s = word_zx x /\ read R8 s = word_zx y /\
          read (memory :> bytes32 (ht_mm_list ctx n 64)) s = ht_seek_low u /\
          read (memory :> bytes32 (word_add ctx (word 32))) s = word_add n (word 1) /\
          read (memory :> bytes64 (word_add ctx (word 16))) s = word_or av flags)
     (ht_mm_pass_frame ctx n)`;;

let HT_MATCH_PASS = prove
 (ht_match_pass_spec,
  REWRITE_TAC[ht_mm_pass_frame;ht_seek_low] THEN ht_mm_start THEN ht_mm_bounds THEN
  ht_match_steps [1] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_match_steps (2--8) THEN ht_match_finish);;
