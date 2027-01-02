(* The assignment epoch is read only after the variable tag check. Both
   append counters are compared before any address uses the count. *)
needs "../../proof/bin_match_app.ml";;

let ht_mm_slot = new_definition
 `ht_mm_slot (ctx:int64) (i:int32) k =
     word_add ctx (word(8 * val i + (327744 + k)))`;;

let ht_mm_list = new_definition
 `ht_mm_list (ctx:int64) (n:int32) k = word_add ctx (word(4 * val n + k))`;;

let HT_MM_SLOT = prove
 (`!ctx i k. ht_mm_slot ctx i k =
     word_add ctx (word(8 * val (word_zx i:int64) + (327744 + k)))`,
  REWRITE_TAC[ht_mm_slot;HT_BIN_ADDR]);;

let HT_MM_LIST = prove
 (`!ctx n k. ht_mm_list ctx n k = word_add ctx (word(4 * val (word_zx n:int64) + k))`,
  REWRITE_TAC[ht_mm_list;HT_BIN_ADDR]);;

let ht_mm_cmp i = SPEC (mk_comb(`word:num->int32`,mk_small_numeral i))
                (GEN `y:int32` (SPEC_ALL HT_BIN_CMP))
                |> REWRITE_RULE[VAL_WORD;DIMINDEX_32] |> CONV_RULE NUM_REDUCE_CONV
                |> GEN_ALL;;

let ht_mm_start =
  REWRITE_TAC[HT_MM_SLOT;HT_MM_LIST;ADD_CLAUSES;ARITH_RULE `327744 + 4 = 327748`] THEN
  ht_match_start;;

let HT_MATCH_VAR = prove
 (`!pc ctx i (j:int32) (u:int32) st stamp value used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+193) /\
          read RDX s = ctx /\ read R10 s = used /\ read RAX s = word_zx u /\
          read RCX s = word_zx i /\ read R8 s = word_zx j /\
          read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
          read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = stamp /\
          read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = value)
     (\s. read R10 s = used /\
          (if word_ushr u 29 = word 1 then
             if stamp = st then read RIP s = word(pc + (if value = j then 167 else 227))
             else read RIP s = word(pc+233) /\ read RCX s = word_zx i /\ read R8 s = word_zx j
           else read RIP s = word(pc+370)))
     ht_match_regs`,
  ht_mm_start THEN ht_match_steps (1--3) THEN
  ht_seek_split `word_ushr (u:int32) 29 = word 1` THENL [ALL_TAC;ht_match_finish] THEN
  ht_match_steps (4--6) THEN ht_seek_split `(stamp:int32) = st` THENL
   [ht_match_steps [7;8] THEN ht_seek_split `(value:int32) = j`;ALL_TAC] THEN ht_match_finish);;

let HT_MATCH_CHECK_SET = prove
 (`!pc nt ctx i j tx ty n used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+233) /\
          read RSI s = nt /\ read RDX s = ctx /\ read R10 s = used /\
          read RCX s = word_zx i /\ read R8 s = word_zx j /\
          read (memory :> bytes32 (word_add ctx (word 28))) s = n /\
          read (memory :> bytes32 (ht_bin_index nt i)) s = tx /\
          read (memory :> bytes32 (ht_bin_index nt j)) s = ty)
     (\s. if val n < 65536 /\ tx = ty then
            read RIP s = word(pc+255) /\ read R10 s = used /\ read R11 s = word_zx n /\
            read RCX s = word_zx i /\ read R8 s = word_zx j
          else read RIP s = word(pc+370))
     ht_match_regs`,
  ht_mm_start THEN ht_match_steps (1--3) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_mm_cmp 65536]) THEN ht_seek_split `val(n:int32) < 65536` THENL
   [ht_match_steps (4--6) THEN ht_seek_split `(tx:int32) = ty`;ALL_TAC] THEN ht_match_finish);;

let HT_MATCH_CHECK_PASS = prove
 (`!pc nodes ctx i j (u:int32) v x y n used.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_match_mc /\ read RIP s = word(pc+306) /\
          read RDI s = nodes /\ read RDX s = ctx /\ read R10 s = used /\ read RAX s = word_zx u /\
          read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
          read (memory :> bytes32 (ht_bin_slot nodes j 0)) s = v /\
          read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = x /\
          read (memory :> bytes32 (ht_bin_slot nodes j 4)) s = y /\
          read (memory :> bytes32 (word_add ctx (word 32))) s = n)
     (\s. if u = v then
            if val n < 16384 then
              read RIP s = word(pc+335) /\ read R10 s = used /\ read R11 s = word_zx n /\
              read RAX s = word_zx u /\ read RCX s = word_zx x /\ read R8 s = word_zx y
            else read RIP s = word(pc+370)
          else read RIP s = word(pc+227))
     ht_match_regs`,
  ht_mm_start THEN ht_match_steps [1;2] THEN ht_seek_split `(u:int32) = v` THENL
   [ht_match_steps (3--7) THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_mm_cmp 16384]) THEN
    ht_seek_split `val(n:int32) < 16384`;ALL_TAC] THEN ht_match_finish);;
