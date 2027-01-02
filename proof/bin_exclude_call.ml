(* Preserve the candidate and the path cursor across a free-variable query. *)
needs "../../proof/bin_exclude_code.ml";;

let ht_ex_saved = new_definition
 `ht_ex_saved pc stack ctx k m (s:x86state) <=>
     read (memory :> bytes64 (word_sub stack (word 32))) s = word(pc+59) /\
     read (memory :> bytes64 (word_sub stack (word 24))) s = m /\
     read (memory :> bytes64 (word_sub stack (word 16))) s = k /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = ctx`;;

let ht_ex_stack_step =
  let ths = map WORD_RULE
    [`word_sub (word_sub s (word 8)) (word 8):int64 = word_sub s (word 16)`;
     `word_sub (word_sub s (word 16)) (word 8):int64 = word_sub s (word 24)`;
     `word_sub (word_sub s (word 24)) (word 8):int64 = word_sub s (word 32)`;
     `word_add (word_sub s (word 24)) (word 8):int64 = word_sub s (word 16)`;
     `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`;
     `word_add (word_sub s (word 8)) (word 8):int64 = s`] in
  fun k -> ht_ex_steps [k] THEN RULE_ASSUM_TAC (REWRITE_RULE ths);;

let HT_EX_CALL = prove
 (`!pc stack nodes ctx work k m (i:int32) f.
    nonoverlapping (word pc,LENGTH ht_bin_exclude_mc) (word_sub stack (word 32),32)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word(pc+47) /\
          read RSP s = stack /\ read RDI s = nodes /\ read RSI s = ctx /\ read R9 s = work /\
          read R11 s = m /\ read R10 s = k /\ read R8 s = word_zx i /\ read RDX s = f)
     (\s. read RIP s = word(pc+78) /\ read RSP s = word_sub stack (word 32) /\
          C_ARGUMENTS [nodes;ctx;f;word 0;word_zx i;work] s /\
          ht_ex_saved pc stack ctx k m s)
     (MAYCHANGE [RIP;RSP;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32))])`,
  REWRITE_TAC[ht_ex_saved] THEN ht_ex_start THEN
  EVERY (map ht_ex_stack_step (1--5)) THEN ht_ex_finish);;

let HT_EX_BACK = prove
 (`!pc stack nodes ctx work k m (i:int32) f r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_exclude_mc /\ read RIP s = word(pc+59) /\
          read RSP s = word_sub stack (word 24) /\ read RDI s = nodes /\ read R9 s = work /\
          read R8 s = word_zx i /\ read RDX s = f /\ read RAX s = r /\
          ht_ex_saved pc stack ctx k m s)
     (\s. read RSP s = stack /\ read RDI s = nodes /\ read RSI s = ctx /\ read R9 s = work /\
          read R11 s = m /\ read R10 s = k /\ read R8 s = word_zx i /\ read RDX s = f /\
          read RIP s = word(pc+(if r = word 0 then 9 else 69)))
     (MAYCHANGE [RIP;RSP;RSI;R10;R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_ex_saved] THEN ht_ex_start THEN
  EVERY (map ht_ex_stack_step (1--3)) THEN ht_ex_steps [4;5] THEN
  ht_seek_split `(r:int64) = word 0` THEN ht_ex_finish);;

let HT_EX_CALL_KEEP = ht_bin_preserve_rule HT_EX_CALL `[(word_sub stack (word 32):int64,32)]`;;
let HT_EX_BACK_KEEP = ht_bin_preserve_rule HT_EX_BACK `[]:(int64#num)list`;;
