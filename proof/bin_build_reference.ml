(* The hint may name any word. The type lookup is reachable only
   for a live ID, and the matcher is asked only at equal types. *)
needs "../../proof/bin_build_hint.ml";;

let HT_BB_FETCH = prove
 (`!pc ctl i used ptr lim j.
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_add ctl (word 8),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+607) /\
          read R8 s = ctl /\ read RCX s = i /\ read R10 s = used /\
          read (memory :> bytes64 (word_add ctl (word 8))) s = ptr /\
          read (memory :> bytes64 (word_add ctl (word 16))) s = lim /\
          (val ptr < val lim ==> read (memory :> bytes32 ptr) s = j))
     (\s. read RCX s = i /\ read R10 s = used /\
          (if val ptr < val lim then
             read RIP s = word(pc+628) /\ read RAX s = word_zx j /\
             read (memory :> bytes64 (word_add ctl (word 8))) s = word_add ptr (word 4)
           else read RIP s = word(pc+673)))
     (ht_bb_cursor_frame ctl 8)`,
  REWRITE_TAC[ht_bb_cursor_frame] THEN ht_bb_start THEN ht_bb_steps (1--3) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[HT_BB_CMP]) THEN
  ht_seek_split `val(ptr:int64) < val(lim:int64)` THENL
   [ht_bb_steps (4--6);ALL_TAC] THEN ht_bb_finish);;

let HT_BB_NONZERO = prove
 (`!j:int32. 1 <= val j <=> ~(j = word 0)`,
  REWRITE_TAC[ARITH_RULE `1 <= j <=> ~(j = 0)`;VAL_EQ_0]);;

let HT_BB_LIVE = prove
 (`!pc ctl i used (j:int32) n p.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+628) /\
          read R8 s = ctl /\ read RCX s = i /\ read R10 s = used /\ read RAX s = word_zx j /\
          read (memory :> bytes32 ctl) s = n /\
          read (memory :> bytes32 (word_add ctl (word 4))) s = p)
     (\s. read RCX s = i /\ read R10 s = used /\ read RAX s = word_zx j /\
          read RIP s = word(pc+(if ht_bin_live 1 (val n) (val p) j then 650 else 673)))
     ht_bb_regs`,
  let done_tac = ht_bb_finish THEN
    ASM_REWRITE_TAC[ht_bin_live;HT_BB_NONZERO;GSYM NOT_LT] in
  ht_bb_start THEN ht_bb_steps [1;2] THEN ht_seek_split `j:int32 = word 0` THENL
   [done_tac THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ARITH];ALL_TAC] THEN
  ht_bb_steps [3;4] THEN ht_seek_split `val(j:int32) < val(n:int32)` THENL
   [done_tac;ALL_TAC] THEN
  ht_bb_steps [5;6] THEN ht_seek_split `val(j:int32) < 4194304` THENL
   [done_tac;ALL_TAC] THEN
  ht_bb_steps [7;8] THEN ht_seek_split `val(j:int32) < val(p:int32)` THEN done_tac);;

let HT_BB_EQUAL = prove
 (`!pc nt i j used k l.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word(pc+650) /\
          read RSI s = nt /\ read RCX s = word_zx i /\ read RAX s = word_zx j /\ read R10 s = used /\
          read (memory :> bytes32 (ht_bin_index nt i)) s = k /\
          read (memory :> bytes32 (ht_bin_index nt j)) s = l)
     (\s. read RCX s = word_zx i /\ read R10 s = used /\ read RAX s = word_zx j /\
          read RIP s = word(pc+(if l = k then 660 else 673)))
     ht_bb_regs`,
  ht_bb_start THEN ht_bb_steps (1--3) THEN ht_seek_split `l:int32 = k` THEN ht_bb_finish);;
