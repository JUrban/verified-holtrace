(* The driver starts with empty heads, no precomputed projections and no
   checked claims. The validator must reestablish the link on success. *)
needs "../outer-proof/projection_queue.ml";;

let ht_projection_blank = new_definition
 `ht_projection_blank (p,cap,base,tbl,masks,cache,wire,limit:num) s <=>
    read (memory :> bytes64 p) s = base /\
    read (memory :> bytes64 (word_add p (word 8))) s = word 0 /\
    read (memory :> bytes64 (word_add p (word 16))) s = word cap /\
    read (memory :> bytes64 (word_add p (word 24))) s = tbl /\
    read (memory :> bytes64 (word_add p (word 32))) s = masks /\
    read (memory :> bytes64 (word_add p (word 40))) s = cache /\
    read (memory :> bytes64 (word_add p (word 48))) s = word 0 /\
    read (memory :> bytes64 (word_add p (word 56))) s = wire /\
    ht_clear_heads tbl s`;;

let HT_PROJECTION_EMPTY = prove
 (`!pool s. ht_projection_blank pool s ==>
     ht_projection pool (\i:num x:type. F) (\i:num x:term. F) s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_projection_blank;ht_clear_heads;ht_projection] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [REWRITE_TAC[ht_codes];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:ht_local. F`;`[]:int64 list`;`0`] THEN
  ASM_REWRITE_TAC[ht_mstore;HT_GRAPH_EMPTY;ht_mmasks;HT_DICTIONARY_EMPTY;LENGTH;LE_0;
                  HT_PLAIN_PREFIX_EMPTY;HT_CACHE_EMPTY;ARITH_RULE `~(0 < i /\ i <= 0)`]);;

let HT_LINK_INITIAL = prove
 (`!pool layout classes s.
    ht_blank layout classes s /\ ht_projection_blank pool s ==> ht_linked pool layout [] [] s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_linked] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:type. F`;`\i:num x:term. F`] THEN
  ASM_MESON_TAC[HT_KNOWN_EMPTY;HT_BLANK;HT_PROJECTION_EMPTY]);;

let ht_link_state = new_definition
 `ht_link_state pool pc stack layout classes areas cells ends room limit code keep =
     ht_ready pc stack layout classes
       (ht_queue_aux layout pc areas (ht_link_aux pool layout
         (ht_proof_aux (FST layout) pc cells ends room limit code))) keep`;;

let HT_LINK_STATE = prove
 (`!pool pc stack layout classes areas cells ends room limit code keep a bs st s.
    ht_link_state pool pc stack layout classes areas cells ends room limit code keep a bs st s <=>
    ht_check_state pc stack layout classes areas cells ends room limit code keep a bs st s /\
    ht_linked pool layout (FST st) (FST(SND st)) s`,
  REWRITE_TAC[ht_link_state;ht_check_state;HT_READY_PARTS;ht_queue_aux;ht_link_aux;FST;SND] THEN
  MESON_TAC[]);;

