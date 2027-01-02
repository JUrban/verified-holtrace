(* The innermost matching entry on either side decides a leaf comparison.
   Both marked variables must occur in that same entry. *)
needs "../../proof/bin_alpha_code.ml";;

let HT_ALPHA_LEAF = prove
 (`!pc (i:int32) (j:int32) mask used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+215) /\
          read RDX s = word_zx i /\ read RCX s = word_zx j /\
          read R9 s = used /\ read R10 s = mask)
     (\s. read RIP s = word(pc+230) /\ read R9 s = used /\ read R10 s = mask /\
          read RDX s = word_zx (ht_seek_mark i) /\ read RCX s = word_zx (ht_seek_mark j) /\
          read RAX s = used)
     ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps (1--3) THEN ht_alpha_finish);;

let HT_ALPHA_SCAN_EMPTY = prove
 (`!pc (m:int32) (n:int32) mask used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+230) /\
          read RDX s = word_zx m /\ read RCX s = word_zx n /\
          read R9 s = used /\ read R10 s = mask /\ read RAX s = word 0)
     (\s. read R9 s = used /\ read R10 s = mask /\
          read RIP s = word(pc + (if m = n then 268 else 252)))
     ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps (1--4) THEN ht_alpha_split `(m:int32) = n` THENL
   [ht_alpha_steps [5];ALL_TAC] THEN ht_alpha_finish);;

let ht_alpha_dec r =
  UNDISCH_THEN `~(word_add k (word 2):int64 = word 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_alpha_rules))) THEN
  ht_alpha_steps [r] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_alpha_rules);;

let HT_ALPHA_SCAN_ONE = prove
 (`!pc work k (m:int32) (n:int32) a b mask used. ~(word_add k (word 2):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+230) /\
          read R8 s = work /\ read RDX s = word_zx m /\ read RCX s = word_zx n /\
          read R9 s = used /\ read R10 s = mask /\ read RAX s = word_add k (word 2) /\
          read (memory :> bytes32 (ht_alpha_slot work k 0)) s = a /\
          read (memory :> bytes32 (ht_alpha_slot work k 4)) s = b)
     (\s. read R9 s = used /\ read R10 s = mask /\
          (if a = m \/ b = n then read RIP s = word(pc + (if a = m /\ b = n then 268 else 252))
           else read RIP s = word(pc+230) /\ read RDX s = word_zx m /\ read RCX s = word_zx n /\
                read RAX s = k))
     ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps [1;2] THEN ht_alpha_dec 3 THEN
  ht_alpha_steps [4;5] THEN ht_alpha_split `(a:int32) = m` THEN
  ht_alpha_steps [6;7] THEN ht_alpha_split `(b:int32) = n` THEN ht_alpha_finish);;

let HT_ALPHA_POP_EMPTY = prove
 (`!pc. ensures x86
    (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+268) /\
         read R9 s = word 0)
    (\s. read RIP s = word(pc+302))
    ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps [1;2] THEN ht_alpha_finish);;

let HT_ALPHA_POP_ONE = prove
 (`!pc work k a b mask saved. ~(word_add k (word 2):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_alpha_mc /\ read RIP s = word(pc+268) /\
          read R8 s = work /\ read R9 s = word_add k (word 2) /\ read R10 s = mask /\
          read (memory :> bytes32 (ht_alpha_slot work k 0)) s = a /\
          read (memory :> bytes32 (ht_alpha_slot work k 4)) s = b /\
          read (memory :> bytes64 (ht_alpha_slot work k 8)) s = saved)
     (\s. read R9 s = k /\
          (if bit 31 a then read RIP s = word(pc+268) /\ read R10 s = saved
           else read RIP s = word(pc+6) /\ read R10 s = mask /\
                read RDX s = word_zx a /\ read RCX s = word_zx b))
     ht_alpha_regs`,
  ht_alpha_start THEN ht_alpha_steps [1;2] THEN ht_alpha_dec 3 THEN
  ht_alpha_steps (4--6) THEN ht_alpha_split `bit 31 (a:int32)` THEN
  ht_alpha_steps [7;8] THEN ht_alpha_finish);;
