(* The counters hold the sizes of two unvisited list tails. Each load
   of a key is preceded by a nonzero test and a decrement. *)
needs "../../proof/bin_capture_code.ml";;

let ht_cp_dec reg =
  UNDISCH_THEN (subst [reg,`r:int64`] `~(word_add (r:int64) (word 1) = word 0)`)
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_seek_rules))) THEN
  ht_cp_steps [3] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules);;

let HT_CP_OUTER = prove
 (`!pc nodes ctx n i f mask bt.
    ~(word_add (word_zx n) (word 1):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+20) /\
          read RDI s = nodes /\ read RSI s = ctx /\ read R11 s = word_add (word_zx n) (word 1) /\
          read (memory :> bytes32 (ht_mm_list ctx n 64)) s = i /\
          read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = f /\
          read (memory :> bytes64 ctx) s = mask /\
          read (memory :> bytes64 (word_add ctx (word 8))) s = bt)
     (\s. read R11 s = word_zx n /\ read R8 s = word_zx i /\ read RDX s = f /\
          read RIP s = word(pc+(if word_and f (word_or mask bt) = word 0 then 20 else 57)))
     ht_cp_regs`,
  ht_cp_start THEN ht_cp_steps [1;2] THEN ht_cp_dec `word_zx (n:int32):int64` THEN
  ht_cp_steps (4--6) THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN
  ht_cp_steps (7--11) THEN
  ht_seek_split `word_and (f:int64) (word_or mask bt) = word 0` THEN ht_cp_finish THEN
  ONCE_REWRITE_TAC[WORD_AND_SYM] THEN ASM_REWRITE_TAC[]);;

let HT_CP_SELF = prove
 (`!pc ctx k i f st stamp value m.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+57) /\
          read RSI s = ctx /\ read R11 s = k /\ read R8 s = word_zx i /\ read RDX s = f /\
          read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
          read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = stamp /\
          read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = value /\
          read (memory :> bytes32 (word_add ctx (word 28))) s = m)
     (\s. if stamp = st /\ ~(value = i) then read RIP s = word(pc+136)
          else read RIP s = word(pc+84) /\ read R11 s = k /\ read R8 s = word_zx i /\
               read RDX s = f /\ read R10 s = word_zx m)
     ht_cp_regs`,
  ht_cp_start THEN ht_cp_steps (1--3) THEN ht_seek_split `(stamp:int32) = st` THENL
   [ht_cp_steps [4;5] THEN ht_seek_split `(value:int32) = i` THENL
     [ht_cp_steps [6];ALL_TAC];ht_cp_steps [4]] THEN ht_cp_finish);;

let HT_CP_INNER = prove
 (`!pc ctx k m (i:int32) j f value.
    ~(word_add (word_zx m) (word 1):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_capture_mc /\ read RIP s = word(pc+84) /\
          read RSI s = ctx /\ read R11 s = k /\ read R8 s = word_zx i /\ read RDX s = f /\
          read R10 s = word_add (word_zx m) (word 1) /\
          read (memory :> bytes32 (ht_mm_list ctx m 65600)) s = j /\
          read (memory :> bytes32 (ht_mm_slot ctx j 4)) s = value)
     (\s. read R11 s = k /\ read R8 s = word_zx i /\ read RDX s = f /\ read R10 s = word_zx m /\
          (if j = i then read RIP s = word(pc+84)
           else read RIP s = word(pc+112) /\ read RAX s = word_zx value))
     ht_cp_regs`,
  ht_cp_start THEN ht_cp_steps [1;2] THEN ht_cp_dec `word_zx (m:int32):int64` THEN
  ht_cp_steps (4--6) THEN ht_seek_split `(j:int32) = i` THENL
   [ALL_TAC;ht_cp_steps [7]] THEN ht_cp_finish);;
