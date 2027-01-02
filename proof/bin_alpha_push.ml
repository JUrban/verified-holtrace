(* Dispatch checks the other tag before using a child as a graph ID.
   In particular the binder type reads are only on the ABS/ABS path. *)
needs "../../proof/bin_alpha_scan.ml";;

let ht_alpha_agree = new_definition
 `ht_alpha_agree (u:int32) (v:int32) <=>
    if bit 31 u then bit 31 v else ~(val v < 1610612736) /\ ~bit 31 v`;;

let HT_ALPHA_TAG = prove
 (`!pc (i:int32) (j:int32) (u:int32) (v:int32) mask used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\
          read RIP s = word(pc + (if bit 31 u then 129 else 69)) /\
          read R11 s = word_zx u /\ read RDX s = word_zx v /\
          read RAX s = word_shl (word_zx i) 4 /\ read RCX s = word_shl (word_zx j) 4 /\
          read R9 s = used /\ read R10 s = mask)
     (\s. if ht_alpha_agree u v then
            read RIP s = word(pc + (if bit 31 u then 133 else 89)) /\
            read R11 s = word_zx u /\ read RDX s = word_zx v /\
            read RAX s = word_shl (word_zx i) 4 /\ read RCX s = word_shl (word_zx j) 4 /\
            read R9 s = used /\ read R10 s = mask
          else read RIP s = word(pc+252))
     ht_alpha_regs`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bit 31 (u:int32)` THEN
  ASM_REWRITE_TAC[ht_alpha_agree] THEN ht_alpha_start THEN ht_alpha_steps [1;2] THENL
   [ht_alpha_split `bit 31 (v:int32)` THEN ht_alpha_finish;
    ht_alpha_split `val(v:int32) < 1610612736` THENL [ht_alpha_finish;ALL_TAC] THEN
    ht_alpha_steps [3;4] THEN ht_alpha_split `bit 31 (v:int32)` THEN ht_alpha_finish]);;

let ht_alpha_push = new_definition
 `ht_alpha_push work used =
    ht_alpha_regs ,, MAYCHANGE [memory :> bytes (ht_alpha_slot work used 0,16)]`;;

let HT_ALPHA_APP = prove
 (`!pc nodes work i j u v x y mask used.
    ALL (\r. nonoverlapping r (ht_alpha_slot work used 0,16))
        [(word pc,LENGTH ht_bin_alpha_mc);(ht_bin_slot nodes j 4,4)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+89) /\
          read RDI s = nodes /\ read R8 s = work /\ read R9 s = used /\ read R10 s = mask /\
          read R11 s = word_zx u /\ read RDX s = word_zx v /\
          read RAX s = word_shl (word_zx i) 4 /\ read RCX s = word_shl (word_zx j) 4 /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = x /\
          read (memory :> bytes32 (ht_bin_slot nodes j 4)) s = y)
     (\s. read RIP s = word(pc+6) /\ read R9 s = word_add used (word 2) /\ read R10 s = mask /\
          read RDX s = word_zx (ht_seek_low u) /\ read RCX s = word_zx (ht_seek_low v) /\
          read (memory :> bytes32 (ht_alpha_slot work used 0)) s = x /\
          read (memory :> bytes32 (ht_alpha_slot work used 4)) s = y)
     (ht_alpha_push work used)`,
  REWRITE_TAC[ht_alpha_push] THEN ht_alpha_start THEN
  ht_alpha_steps (1--10) THEN ht_alpha_finish);;

let ht_alpha_grow = new_definition
 `ht_alpha_grow (i:int32) j (mask:int64) a b =
    if i = j then mask else word_or (word_or mask a) b`;;

let ht_alpha_bind_spec =
 `!pc nodes nt work i j u v x y a b tx ty mask used.
    ALL (\r. nonoverlapping r (ht_alpha_slot work used 0,16))
        [(word pc,LENGTH ht_bin_alpha_mc);(ht_bin_slot nodes i 4,4);(ht_bin_slot nodes j 4,4);
         (ht_bin_index nt (ht_seek_low u),4);(ht_bin_index nt (ht_seek_low v),4);
         (ht_bin_slot nodes (ht_seek_low u) 8,8);(ht_bin_slot nodes (ht_seek_low v) 8,8)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+133) /\
          read RDI s = nodes /\ read RSI s = nt /\ read R8 s = work /\
          read R9 s = used /\ read R10 s = mask /\
          read R11 s = word_zx u /\ read RDX s = word_zx v /\
          read RAX s = word_shl (word_zx i) 4 /\ read RCX s = word_shl (word_zx j) 4 /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = x /\
          read (memory :> bytes32 (ht_bin_slot nodes j 4)) s = y /\
          read (memory :> bytes32 (ht_bin_index nt (ht_seek_low u))) s = tx /\
          read (memory :> bytes32 (ht_bin_index nt (ht_seek_low v))) s = ty /\
          read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low u) 8)) s = a /\
          read (memory :> bytes64 (ht_bin_slot nodes (ht_seek_low v) 8)) s = b)
     (\s. if tx = ty then
            read RIP s = word(pc+6) /\ read R9 s = word_add used (word 2) /\
            read R10 s = ht_alpha_grow (ht_seek_low u) (ht_seek_low v) mask a b /\
            read RDX s = word_zx x /\ read RCX s = word_zx y /\
            read (memory :> bytes32 (ht_alpha_slot work used 0)) s = u /\
            read (memory :> bytes32 (ht_alpha_slot work used 4)) s = v /\
            read (memory :> bytes64 (ht_alpha_slot work used 8)) s = mask
          else read RIP s = word(pc+252))
     (ht_alpha_push work used)`;;

let HT_ALPHA_BIND = prove
 (ht_alpha_bind_spec,
  REWRITE_TAC[ht_alpha_push;ht_alpha_grow;ht_seek_low] THEN ht_alpha_start THEN
  ht_alpha_steps (1--5) THEN RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules) THEN
  ht_alpha_steps (6--8) THEN ht_alpha_split `(tx:int32) = ty` THENL
   [ALL_TAC;ht_alpha_finish] THEN
  ht_alpha_steps (9--11) THEN
  ht_alpha_split `word_and (v:int32) (word 134217727) = word_and u (word 134217727)` THENL
   [ht_alpha_steps (12--15);ht_alpha_steps (12--19)] THEN ht_alpha_finish);;
