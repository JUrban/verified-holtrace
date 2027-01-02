(* The shared-function shortcut avoids both stack traffic and a second
   trip through dispatch. Identity alone does not permit the shortcut. *)
needs "../../proof/bin_match_code.ml";;

let HT_MATCH_APP_TAG = prove
 (`!pc nodes (i:int32) j (u:int32) v used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+51) /\
          read RDI s = nodes /\ read R10 s = used /\ read RAX s = word_zx u /\
          read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
          read (memory :> bytes32 (ht_bin_slot nodes j 0)) s = v)
     (\s. if val v < 1610612736 \/ bit 31 v then read RIP s = word(pc+370)
          else read RIP s = word(pc+87) /\ read R10 s = used /\
               read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
               read RCX s = word_zx (ht_seek_low u) /\ read RAX s = word_zx (ht_seek_low v))
     ht_match_regs`,
  ht_match_start THEN ht_match_steps (1--5) THEN
  ht_seek_split `val(v:int32) < 1610612736` THENL [ht_match_finish;ALL_TAC] THEN
  ht_match_steps [6;7] THEN ht_seek_split `bit 31 (v:int32)` THENL
   [ALL_TAC;ht_match_steps [8]] THEN ht_match_finish);;

let HT_MATCH_APP_SHORT = prove
 (`!pc nodes ctx i j (l:int32) (r:int32) x y mask flags used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+87) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read R10 s = used /\
          read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
          read RCX s = word_zx l /\ read RAX s = word_zx r /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = x /\
          read (memory :> bytes32 (ht_bin_slot nodes j 4)) s = y /\
          read (memory :> bytes64 (ht_bin_slot nodes r 8)) s = flags /\
          read (memory :> bytes64 ctx) s = mask)
     (\s. read R10 s = used /\
          (if r = l /\ word_and mask flags = word 0 then
             read RIP s = word(pc+3) /\ read RCX s = word_zx x /\ read R8 s = word_zx y
           else read RIP s = word(pc+119) /\
               read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
               read RCX s = word_zx l /\ read RAX s = word_zx r))
     ht_match_regs`,
  ht_match_start THEN ht_match_steps [1;2] THEN ht_seek_split `(r:int32) = l` THENL
   [ht_match_steps (3--6) THEN ht_seek_split `word_and (mask:int64) flags = word 0` THENL
     [ht_match_steps (7--9);ht_match_steps [7]];ALL_TAC] THEN ht_match_finish);;

let ht_match_push = new_definition
 `ht_match_push work used =
    ht_match_regs ,, MAYCHANGE [memory :> bytes (ht_match_pair work used 0,8)]`;;

let HT_MATCH_APP_PUSH = prove
 (`!pc nodes work i j (l:int32) (r:int32) x y used.
    ALL (\a. nonoverlapping a (ht_match_pair work used 0,8))
        [(word pc,LENGTH ht_bin_match_mc);(ht_bin_slot nodes j 4,4)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+119) /\
          read RDI s = nodes /\ read R9 s = work /\ read R10 s = used /\
          read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
          read RCX s = word_zx l /\ read RAX s = word_zx r /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = x /\
          read (memory :> bytes32 (ht_bin_slot nodes j 4)) s = y)
     (\s. if val used < 134217728 then
            read RIP s = word(pc+3) /\ read R10 s = word_add used (word 1) /\
            read RCX s = word_zx l /\ read R8 s = word_zx r /\
            read (memory :> bytes32 (ht_match_pair work used 0)) s = x /\
            read (memory :> bytes32 (ht_match_pair work used 4)) s = y
          else read RIP s = word(pc+370))
     (ht_match_push work used)`,
  REWRITE_TAC[ht_match_push] THEN ht_match_start THEN ht_match_steps [1;2] THEN
  ht_seek_split `val(used:int64) < 134217728` THENL
   [ht_match_steps (3--9);ALL_TAC] THEN ht_match_finish);;

(* When the array is full its next slot need not be mapped at all. *)
let HT_MATCH_FULL = prove
 (`!pc used. ~(val (used:int64) < 134217728)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+119) /\
          read R10 s = used)
     (\s. read RIP s = word(pc+370)) ht_match_regs`,
  ht_match_start THEN ht_match_steps [1;2] THEN
  ht_seek_split `val(used:int64) < 134217728` THEN ht_match_finish);;
