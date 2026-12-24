(* The initial type directory has one entry for the built-in type
   operator ind. Its stamp is Bool. The marker is the private Ind leaf. *)
needs "../../proof/typed_seed.ml";;
needs "../../proof/typed_a_live.ml";;

let ht_td_ind = new_definition
 `ht_td_ind ctx p q limit b s <=>
    read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = word 1 /\
    read (memory :> bytes64 (word_add ctx (word 472))) s = word 2 /\
    read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
    read (memory :> bytes64 (word_add ctx (word 488))) s = word limit /\
    read (memory :> bytes64 p) s = b /\
    read (memory :> bytes64 (word_add p (word 8))) s = word 3 /\
    read (memory :> bytes64 (word_add p (word 16))) s = word 0 /\
    read (memory :> bytes64 (word_add p (word 24))) s = word 1 /\
    ht_input s b [word 105;word 110;word 100]`;;

let HT_TD_IND_NAME = prove
 (`ht_symbol (MAP val [word 105:byte;word 110;word 100]) = SOME "ind"`,
  REWRITE_TAC[HT_SYMBOL_BYTES;NOT_CONS_NIL;MAP] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[ht_char] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TD_DIRECTORY = prove
 (`!ctx p q limit b s root pins.
    ht_td_ind ctx p q limit b s /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = root /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s ==>
    ht_aw_live ctx [] [] ht_td_seed [(p,32);(b,3)] p q root pins 2 limit s`,
  REWRITE_TAC[ht_td_ind;ht_aw_live;ht_ck_tables;ht_b_directory;ht_operators;
    FILTER;ht_bij_store;ht_catalog;MEM;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_td_seed;ARITH] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN REWRITE_TAC[ht_op_row] THEN
  MAP_EVERY EXISTS_TAC [`b:int64`;`[word 105:byte;word 110;word 100]`;`1`] THEN
  ASM_REWRITE_TAC[HT_TD_IND_NAME;ht_td_seed;ht_stamp;LENGTH;ARITH]);;
