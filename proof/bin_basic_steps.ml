(* The beta handler requires the argument ID to be exactly the
   binder ID. The assumption handler insists on type row zero. *)
needs "../../proof/bin_basic_code.ml";;

let ht_br_beta = new_definition
 `ht_br_beta (u:int32) (v:int32) x <=>
     word_ushr u 29 = word 3 /\ word_ushr v 29 = word 4 /\ ht_seek_low v = x`;;

let HT_BR_BETA = prove
 (`!pc nodes kt i z u v x body.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word(pc+58) /\
          read RDI s = nodes /\ read RCX s = word_zx i /\ read R10 s = kt /\ read R11 s = z /\
          read R9 s = word 0 /\
          read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = u /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = x /\
          read (memory :> bytes32 (ht_bin_slot nodes (ht_seek_low u) 0)) s = v /\
          read (memory :> bytes32 (ht_bin_slot nodes (ht_seek_low u) 4)) s = body)
     (\t. if ht_br_beta u v x then
            read RIP t = word(pc+165) /\ read R10 t = kt /\ read R11 t = z /\
            read RCX t = word_zx i /\ read R8 t = word_zx body /\ read R9 t = word 0
          else read RIP t = word(pc+124))
     (MAYCHANGE [RIP;RAX;RDX;RSI;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_br_beta] THEN ht_br_start THEN
  ht_br_steps (1--7) THEN ht_seek_split `word_ushr (u:int32) 29 = word 3` THENL
   [ALL_TAC;ht_br_finish] THEN
  ht_br_steps [8;9] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_br_steps (10--14) THEN ht_seek_split `word_ushr (v:int32) 29 = word 4` THENL
   [ALL_TAC;ht_br_finish] THEN
  ht_br_steps (15--17) THEN ht_seek_split `word_and (v:int32) (word 134217727) = x` THENL
   [ht_br_steps [18;19];ALL_TAC] THEN ht_br_finish);;

let HT_BR_ASSUME = prove
 (`!pc stack nodes nt kt i z ty.
    nonoverlapping (word pc,LENGTH ht_bin_basic_mc) (word_sub stack (word 8),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word(pc+132) /\
          read RSP s = stack /\ read RDI s = nodes /\ read RSI s = nt /\ read RCX s = word_zx i /\
          read R10 s = kt /\ read R11 s = z /\
          read (memory :> bytes32 (ht_bin_index nt i)) s = ty)
     (\t. read R10 t = kt /\ read R11 t = z /\
          (if ty = word 0 then
            read RIP t = word(pc+267) /\ read RSP t = word_sub stack (word 8) /\
            read (memory :> bytes64 (word_sub stack (word 8))) t = word(pc+156) /\
            C_ARGUMENTS [nodes;word_zx i] t /\ read R9 t = word_zx (ht_seek_mark i)
           else read RIP t = word(pc+124) /\ read RSP t = stack))
     (MAYCHANGE [RIP;RSP;RSI;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))])`,
  ht_br_start THEN ht_br_steps [1;2] THEN ht_seek_split `ty:int32 = word 0` THENL
   [ht_br_steps (3--6);ALL_TAC] THEN ht_br_finish);;

let HT_BR_SIDES = prove
 (`!pc kt z (l:int32) (r:int32) h.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word(pc+156) /\
          read R10 s = kt /\ read R11 s = z /\ read R9 s = h /\ read RAX s = word_join r l)
     (\t. read RIP t = word(pc+165) /\ read R10 t = kt /\ read R11 t = z /\
          read RCX t = word_zx l /\ read R8 t = word_zx r /\ read R9 t = h)
     (MAYCHANGE [RIP;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_br_start THEN ht_br_steps [1;2;3] THEN ht_br_finish);;

let HT_BR_OUT = prove
 (`!pc kt (ar:int32) (z:int32) l r h.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word(pc+165) /\
          read R10 s = kt /\ read R11 s = word_join ar z /\
          read RCX s = l /\ read R8 s = r /\ read R9 s = h)
     (\t. read RIP t = word(pc+178) /\ C_ARGUMENTS [kt;word_zx z;word_zx ar;l;r;h] t)
     (MAYCHANGE [RIP;RDI;RSI;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_br_start THEN ht_br_steps (1--4) THEN ht_br_finish);;

let HT_BR_FAIL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_basic_mc /\ read RIP s = word(pc+124) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ read RAX t = word 0)
     (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_br_start THEN ht_br_steps [1;2] THEN ht_br_finish);;
