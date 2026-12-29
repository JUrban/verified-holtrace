(* The high half of a filtered head contains a bit for every key
   residue in its collision chain. Only absence is conclusive. *)
needs "../../proof/pool.ml";;

let ht_chain_bit = new_definition
 `ht_chain_bit (k:int64) = val k MOD 32`;;

let ht_chain_mask = new_recursive_definition list_RECURSION
 `(ht_chain_mask [] = word 0:int32) /\
  (ht_chain_mask (CONS (p:num#int64) xs) =
    word_or (ht_chain_mask xs) (word_shl (word 1) (ht_chain_bit (SND p))))`;;

let HT_CHAIN_BIT = prove
 (`!k:int64. val (word_zx k:int32) MOD 32 = ht_chain_bit k`,
  REWRITE_TAC[ht_chain_bit;VAL_WORD_ZX_GEN;DIMINDEX_32;ARITH_RULE `32=2 EXP 5`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN]);;

let HT_CHAIN_MASK = prove
 (`!xs n. bit n (ht_chain_mask xs) <=> ?i k. MEM (i,k) xs /\ n = ht_chain_bit k`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_chain_mask;MEM;BIT_WORD_0;BIT_WORD_OR_ALT] THEN
  STRUCT_CASES_TAC (ISPEC `h:num#int64` (cases "prod")) THEN
  ASM_REWRITE_TAC[SND;BIT_WORD_SHL;BIT_WORD_1;DIMINDEX_32;PAIR_EQ] THEN
  REWRITE_TAC[ht_chain_bit] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `m MOD 32 <= n /\ n < 32 /\ n - m MOD 32 = 0 <=> n = m MOD 32`] THEN
  MESON_TAC[]);;

let HT_CHAIN_SKIP = prove
 (`!xs k. ~bit (ht_chain_bit k) (ht_chain_mask xs) ==> ht_find xs k = 0`,
  REWRITE_TAC[HT_CHAIN_MASK;HT_FIND_ZERO] THEN MESON_TAC[]);;

let HT_CHAIN_PRESENT = prove
 (`!xs k. bit (ht_chain_bit k) (ht_chain_mask xs) ==> ~(ht_head xs = 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_head;ht_chain_mask;BIT_WORD_0;NOT_SUC]);;

let HT_FILTER_MISS = prove
 (`!hash ks k. ~bit (ht_chain_bit k) (ht_chain_mask (ht_bucket hash ks (hash k)))
      ==> ~MEM k ks`,
  REWRITE_TAC[GSYM HT_ID_MISS;ht_id] THEN MESON_TAC[HT_CHAIN_SKIP]);;

let ht_filtered_word = new_definition
 `ht_filtered_word xs:int64 =
    word_join (ht_chain_mask xs) (word(2 * ht_head xs):int32)`;;

let HT_FILTER_EMPTY = prove
 (`ht_filtered_word [] = word 0`,
  REWRITE_TAC[ht_filtered_word;ht_chain_mask;ht_head;MULT_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let HT_FILTER_HALVES = prove
 (`!s p xs.
    read (memory :> bytes64 p) s = ht_filtered_word xs <=>
    read (memory :> bytes32 p) s = word(2 * ht_head xs) /\
    read (memory :> bytes32 (word_add p (word 4))) s = ht_chain_mask xs`,
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);ht_filtered_word;
     prove (`!a:int32. !b c d:int32. word_join a b:int64 = word_join c d <=> b = d /\ a = c`,
       BITBLAST_TAC)]);;
