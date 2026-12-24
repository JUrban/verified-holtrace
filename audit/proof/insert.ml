(* Insert into an initialized bucket table. The key must be fresh. *)
needs "../../proof/chain_mask.ml";;

let ht_storage = new_definition
 `ht_storage hash ks base s <=>
    !d. ht_chain base (ht_bucket hash ks d) s`;;

let ht_heads = new_definition
 `ht_heads hash ks tbl bins s <=>
    !d. d < bins ==>
       read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
       ht_filtered_word (ht_bucket hash ks d)`;;

let HT_LINK_BOUND = prove
 (`!xs i k j. MEM ((i,k),j) (ht_links xs) ==> MEM (i,k) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_links;MEM;PAIR_EQ] THEN ASM_MESON_TAC[]);;

let HT_STORAGE = prove
 (`!hash ks base s. ht_storage hash ks base s <=>
     (!d i k j. i < LENGTH ks /\ MEM ((i,k),j) (ht_links (ht_bucket hash ks d)) ==>
       read (memory :> bytes64 (word_add base (word(16*i)))) s = k) /\
     (!d i k j. i < LENGTH ks /\ MEM ((i,k),j) (ht_links (ht_bucket hash ks d)) ==>
       read (memory :> bytes64 (word_add base (word(16*i+8)))) s = word j)`,
  REWRITE_TAC[ht_storage;ht_chain] THEN
  MESON_TAC[HT_LINK_BOUND;HT_BUCKET;HT_RECORD_BOUND]);;

let HT_STORAGE_CONS = prove
 (`!hash ks k base s.
   ht_storage hash (CONS k ks) base s <=>
   read (memory :> bytes64 (word_add base (word (16 * LENGTH ks)))) s = k /\
   read (memory :> bytes64 (word_add base (word (16 * LENGTH ks + 8)))) s =
     word(2 * ht_head (ht_bucket hash ks (hash k))) /\
   ht_storage hash ks base s`,
  REWRITE_TAC[ht_storage;HT_BUCKET_CONS] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM (MP_TAC o SPEC `(hash:int64->num) k`) THEN
    REWRITE_TAC[HT_CHAIN_CONS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `d:num`) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_CHAIN_CONS] THEN MESON_TAC[];
    STRIP_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[HT_CHAIN_CONS] THEN ASM_MESON_TAC[]]);;

let HT_HEADS_SPLIT = prove
 (`!hash ks tbl bins n s. n < bins ==>
    (ht_heads hash ks tbl bins s <=>
     read (memory :> bytes64 (word_add tbl (word(8*n)))) s =
       ht_filtered_word (ht_bucket hash ks n) /\
     (!d. d < n ==>
       read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
       ht_filtered_word (ht_bucket hash ks d)) /\
     (!d. n < d /\ d < bins ==>
       read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
       ht_filtered_word (ht_bucket hash ks d)))`,
  REWRITE_TAC[ht_heads] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[LT_TRANS];
    STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:num`;`n:num`] LT_CASES) THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;
