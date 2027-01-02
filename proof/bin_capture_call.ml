(* The shared seek code preserves the queried variable, its filter,
   the node base and the scratch pointer. Save the two list cursors and
   the book base in the three remaining words above its return address. *)
needs "../../proof/bin_capture_steps.ml";;

let ht_cp_saved = new_definition
 `ht_cp_saved pc stack ctx k m (s:x86state) <=>
     read (memory :> bytes64 (word_sub stack (word 32))) s = word(pc+126) /\
     read (memory :> bytes64 (word_sub stack (word 24))) s = m /\
     read (memory :> bytes64 (word_sub stack (word 16))) s = k /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = ctx`;;

let ht_cp_stack_step =
  let ths = map WORD_RULE
    [`word_sub (word_sub s (word 8)) (word 8):int64 = word_sub s (word 16)`;
     `word_sub (word_sub s (word 16)) (word 8):int64 = word_sub s (word 24)`;
     `word_sub (word_sub s (word 24)) (word 8):int64 = word_sub s (word 32)`;
     `word_add (word_sub s (word 24)) (word 8):int64 = word_sub s (word 16)`;
     `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`;
     `word_add (word_sub s (word 8)) (word 8):int64 = s`] in
  fun k -> ht_cp_steps [k] THEN RULE_ASSUM_TAC (REWRITE_RULE ths);;

let HT_CP_CALL = prove
 (`!pc stack nodes ctx work k m (i:int32) f (v:int32).
    nonoverlapping (word pc,LENGTH ht_bin_capture_mc) (word_sub stack (word 32),32)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+112) /\
          read RSP s = stack /\ read RDI s = nodes /\ read RSI s = ctx /\ read R9 s = work /\
          read R11 s = k /\ read R10 s = m /\ read R8 s = word_zx i /\ read RDX s = f /\
          read RAX s = word_zx v)
     (\s. read RIP s = word(pc+145) /\ read RSP s = word_sub stack (word 32) /\
          C_ARGUMENTS [nodes;word_zx v;f;word 0;word_zx i;work] s /\
          ht_cp_saved pc stack ctx k m s)
     (MAYCHANGE [RIP;RSP;RSI;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32))])`,
  REWRITE_TAC[ht_cp_saved] THEN ht_cp_start THEN
  EVERY (map ht_cp_stack_step (1--6)) THEN ht_cp_finish);;

let HT_CP_BACK = prove
 (`!pc stack nodes ctx work k m (i:int32) f r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+126) /\
          read RSP s = word_sub stack (word 24) /\ read RDI s = nodes /\ read R9 s = work /\
          read R8 s = word_zx i /\ read RDX s = f /\ read RAX s = r /\
          ht_cp_saved pc stack ctx k m s)
     (\s. read RSP s = stack /\ read RDI s = nodes /\ read RSI s = ctx /\ read R9 s = work /\
          read R11 s = k /\ read R10 s = m /\ read R8 s = word_zx i /\ read RDX s = f /\
          read RIP s = word(pc+(if r = word 0 then 84 else 136)))
     (MAYCHANGE [RIP;RSP;RSI;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_cp_saved] THEN ht_cp_start THEN
  EVERY (map ht_cp_stack_step (1--3)) THEN ht_cp_steps [4;5] THEN
  ht_seek_split `(r:int64) = word 0` THEN ht_cp_finish);;

let HT_CP_CALL_KEEP = ht_bin_preserve_rule HT_CP_CALL `[(word_sub stack (word 32):int64,32)]`;;
let HT_CP_BACK_KEEP = ht_bin_preserve_rule HT_CP_BACK `[]:(int64#num)list`;;
