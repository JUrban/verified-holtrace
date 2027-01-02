(* Return to an application waiting for its left child, or finish a
   pending node. A persistent result must have two persistent children. *)
needs "../../proof/bin_build_bind.ml";;

let ht_bb_top_bit k =
  let n = mk_small_numeral k in
  let th = ISPECL [`x:int32`;n] (CONJUNCT1 WORD_AND_POW2) in
  let mask = rand (lhand (concl th)) in
  let tm = mk_forall (`x:int32`,
    mk_iff (mk_eq(lhand (concl th),`word 0:int32`),mk_neg (list_mk_comb (`bit:num->int32->bool`,[n;`x:int32`])))) in
  let e = NUM_REDUCE_CONV (rand mask) in
  CONV_RULE (ONCE_REWRITE_CONV [e]) (prove(tm,
    GEN_TAC THEN REWRITE_TAC[WORD_AND_POW2;bitval] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV));;

let HT_BB_READY = ht_bb_top_bit 30;;
let HT_BB_CLOSE = ht_bb_top_bit 29;;

let HT_BB_POP = prove
 (`!pc work k h y. ~(word_add k (word 1):int64 = word 0)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+211) /\
          read R9 s = work /\ read R10 s = word_add k (word 1) /\ read RAX s = y /\
          read (memory :> bytes32 (ht_match_pair work k 0)) s = h)
     (\s. read RIP s = word(pc+(if bit 30 h then 277 else 245)) /\ read R10 s = k /\
          read R11 s = word_zx h /\ read RCX s = word_zx (ht_seek_low h) /\ read RAX s = y)
     ht_bb_regs`,
  REWRITE_TAC[ht_seek_low] THEN ht_bb_start THEN ht_bb_steps [1;2] THEN
  UNDISCH_THEN `~(word_add k (word 1):int64 = word 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE (th::ht_seek_rules))) THEN
  ht_bb_steps [3] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_seek_rules) THEN ht_bb_steps (4--8) THEN
  ht_seek_split `bit 30 (h:int32)` THEN ht_bb_finish THEN ASM_REWRITE_TAC[HT_BB_READY]);;

let ht_bb_alloc = new_definition
 `ht_bb_alloc ctl =
    ht_bb_regs ,, MAYCHANGE [memory :> bytes32 ctl;memory :> bytes32 (word_add ctl (word 4))]`;;

let ht_bb_enough = new_definition
 `ht_bb_enough (h:int32) (n:int32) (p:int32) x y <=>
     if bit 31 h then val p < 134217664 /\ ht_bin_pers x /\ ht_bin_pers y
     else val n < 4194240`;;

let HT_BB_ALLOC = prove
 (`!pc ctl work k i h x (y:int32) n p.
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (ctl,8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+277) /\
          read R9 s = work /\ read R10 s = k /\ read R8 s = ctl /\
          read R11 s = word_zx h /\ read RCX s = i /\ read RAX s = word_zx y /\
          read (memory :> bytes32 (ht_match_pair work k 4)) s = x /\
          read (memory :> bytes32 ctl) s = n /\
          read (memory :> bytes32 (word_add ctl (word 4))) s = p)
     (\s. if ht_bb_enough h n p x y then
             read RIP s = word(pc+306) /\ read R10 s = k /\ read R11 s = word_zx h /\
             read RCX s = i /\ read RAX s = word_zx y /\ read R12 s = word_zx x /\
             read R13 s = word_zx (if bit 31 h then p else n) /\
             read (memory :> bytes32 ctl) s = (if bit 31 h then n else word_add n (word 1)) /\
             read (memory :> bytes32 (word_add ctl (word 4))) s =
               (if bit 31 h then word_add p (word 1) else p)
          else read RIP s = word(pc+673))
     (ht_bb_alloc ctl)`,
  let done_tac = ht_bb_finish THEN ASM_REWRITE_TAC[ht_bb_enough;ht_bin_pers;GSYM NOT_LT] in
  REWRITE_TAC[ht_bb_alloc] THEN ht_bb_start THEN ht_bb_steps (1--3) THEN
  ht_seek_split `bit 31 (h:int32)` THENL
   [ht_bb_steps [4;5] THEN ht_seek_split `val(y:int32) < 4194304` THENL
     [done_tac;ALL_TAC] THEN
    ht_bb_steps [6;7] THEN ht_seek_split `val(x:int32) < 4194304` THENL
     [done_tac;ALL_TAC] THEN
    ht_bb_steps (8--10) THEN ht_seek_split `val(p:int32) < 134217664` THENL
     [ht_bb_steps [11;12];ALL_TAC];
    ht_bb_steps (4--6) THEN ht_seek_split `val(n:int32) < 4194240` THENL
     [ht_bb_steps [7];ALL_TAC]] THEN done_tac);;
