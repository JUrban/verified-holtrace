(* The slow path borrows four stack words. RDI, RCX and RDX survive
   ht_bin_seek. The three pushes save the type base and both other IDs. *)
needs "../../proof/bin_abs_code.ml";;

let ht_abs_saved = new_definition
 `ht_abs_saved pc stack nt (y:int32) (z:int32) (s:x86state) <=>
     read (memory :> bytes64 (word_sub stack (word 32))) s = word(pc+246) /\
     read (memory :> bytes64 (word_sub stack (word 24))) s = word_zx z /\
     read (memory :> bytes64 (word_sub stack (word 16))) s = word_zx y /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = nt`;;

let ht_abs_out = new_definition
 `ht_abs_out pc stack nodes nt (x:int32) (y:int32) (z:int32) flags s <=>
     read RIP s = word(pc+273) /\ read RSP s = stack /\ read RDI s = nodes /\
     read RSI s = nt /\ read RCX s = word_zx x /\ read R8 s = word_zx y /\
     read R9 s = word_zx z /\ read R10 s = flags`;;

let HT_BIN_ABS_WRITE = prove
 (`!pc stack ra nodes nt x y z k flags.
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bin_abs_mc);(stack,8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)]
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\
          ht_abs_out pc stack nodes nt x y z flags s /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes32 (word_add stack (word 8))) s = k)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = word 1 /\
          ht_bin_node nodes nt z (ht_seek_mark x) y (ht_abs_index k) flags s)
     (MAYCHANGE [RIP;RSP;RAX;RCX;R9] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32 (ht_bin_index nt z)] ,,
      MAYCHANGE [memory :> bytes (ht_bin_slot nodes z 0,16)])`,
  REWRITE_TAC[ht_abs_out;ht_bin_node;ht_seek_mark;ALLPAIRS;ALL] THEN ht_abs_start THEN
  X86_STEPS_TAC HT_BIN_ABS_EXEC (1--10) THEN ht_abs_finish);;

let ht_abs_stack_step =
  let ths = map WORD_RULE
    [`word_sub (word_sub s (word 8)) (word 8):int64 = word_sub s (word 16)`;
     `word_sub (word_sub s (word 16)) (word 8):int64 = word_sub s (word 24)`;
     `word_sub (word_sub s (word 24)) (word 8):int64 = word_sub s (word 32)`;
     `word_add (word_sub s (word 24)) (word 8):int64 = word_sub s (word 16)`;
     `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`;
     `word_add (word_sub s (word 8)) (word 8):int64 = s`] in
  fun k -> X86_STEPS_TAC HT_BIN_ABS_EXEC [k] THEN RULE_ASSUM_TAC (REWRITE_RULE ths);;

let HT_BIN_ABS_CALL = prove
 (`!pc stack nodes nt (x:int32) (y:int32) (z:int32) fx work.
    nonoverlapping (word pc,LENGTH ht_bin_abs_mc) (word_sub stack (word 32),32)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\ read RIP s = word(pc+225) /\
          read RSP s = stack /\
          C_ARGUMENTS [nodes;nt;fx;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes64 (word_add stack (word 16))) s = work)
     (\s. read RIP s = word(pc+319) /\ read RSP s = word_sub stack (word 32) /\
          C_ARGUMENTS [nodes;word_zx y;fx;word_zx x;word 0;work] s /\
          ht_abs_saved pc stack nt y z s)
     (MAYCHANGE [RIP;RSP;RSI;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32))])`,
  REWRITE_TAC[ht_abs_saved; WORD_RULE
    `word_add s (word 16):int64 = word_add (word_sub s (word 24)) (word 40)`] THEN ht_abs_start THEN
  EVERY (map ht_abs_stack_step (1--7)) THEN ht_abs_finish);;

let HT_BIN_ABS_BACK = prove
 (`!pc stack nodes nt (x:int32) y (z:int32) fx fy (r:int64).
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_abs_mc /\ read RIP s = word(pc+246) /\
          read RSP s = word_sub stack (word 24) /\
          read RDI s = nodes /\ read RCX s = word_zx x /\
          read RDX s = fx /\ read RAX s = r /\
          ht_abs_saved pc stack nt y z s /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy)
     (\s. ht_abs_out pc stack nodes nt x y z
           (if (word_zx r:int32) = word 0 then word_and fy (word_not fx) else fy) s)
     (MAYCHANGE [RIP;RSP;RSI;RDX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_abs_out;ht_abs_saved] THEN ht_abs_start THEN
  EVERY (map ht_abs_stack_step (1--3)) THEN X86_STEPS_TAC HT_BIN_ABS_EXEC (4--8) THEN
  ht_bin_branch `(word_zx (r:int64):int32) = word 0` THENL
   [X86_STEPS_TAC HT_BIN_ABS_EXEC [9;10];ALL_TAC] THEN ht_abs_finish);;
