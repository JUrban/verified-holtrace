(* The VM reads octets. The streamer reads 16-bit words. Both views
   start at the actual pointers in the streamer's descriptors. *)
needs "../../proof/scale_gate.ml";;
needs "../../proof/typed_instance.ml";;

let ht_scale_octets = new_recursive_definition list_RECURSION
 `(ht_scale_octets (m:int64->byte) p ([]:int16 list) = []) /\
  (ht_scale_octets m p (CONS w ws) =
    CONS (read (bytes8 p) m)
      (CONS (read (bytes8 (word_add p (word 1))) m)
            (ht_scale_octets m (word_add p (word 2)) ws)))`;;

let ht_scale_items = new_definition
 `ht_scale_items (ptr:int64) (ws:int16 list) axs vectors =
   CONS (ptr,ws) (CONS (axs 0) (CONS (axs 1) (CONS (axs 2) vectors)))`;;

let ht_scale_files = new_definition
 `ht_scale_files m ptr ws axs vectors =
   MAP (\v. ht_scale_octets m (FST v) (SND v)) (ht_scale_items ptr ws axs vectors)`;;

let HT_SCALE_HALFWORD = prove
 (`!m p. val(read (bytes16 p) (m:int64->byte)) =
         val(read (bytes8 p) m) + 256 * val(read (bytes8 (word_add p (word 1))) m)`,
  REWRITE_TAC[BYTES16_WBYTES;VAL_READ_WBYTES;DIMINDEX_16;ARITH_RULE `16 DIV 8 = 2`] THEN
  REPEAT GEN_TAC THEN MP_TAC (ISPECL [`p:int64`;`1`;`1`;`m:int64->byte`] READ_BYTES_COMBINE) THEN
  REWRITE_TAC[READ_BYTES_BYTES8;ARITH]);;

let HT_SCALE_UNPACK = prove
 (`!ws p s. ht_ex_words p ws s ==>
     ht_scale_unpack (MAP val (ht_scale_octets (read memory s) p ws)) 256 = MAP val ws`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ex_words;ht_scale_octets;ht_scale_unpack;MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(read (bytes8 p) (read memory s)) = 256)` ASSUME_TAC THENL
   [MP_TAC (ISPEC `read (bytes8 p) (read memory s):byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;
    ASM_SIMP_TAC[GSYM HT_SCALE_HALFWORD;GSYM READ_COMPONENT_COMPOSE]]);;

let HT_SCALE_ROWS = prove
 (`!vs pin s. ht_td_vectors pin vs s ==>
      MAP (\bs. ht_scale_unpack bs 256)
        (MAP (MAP val) (MAP (\v. ht_scale_octets (read memory s) (FST v) (SND v)) vs))
      = ht_td_words vs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_vectors;ht_td_vector;ht_sg_goal;ht_td_words;MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[HT_SCALE_UNPACK;CONS_11;ht_td_words]);;

let HT_SCALE_VIEWS = prove
 (`!ctx ptr ws axs vr vectors s.
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s ==>
    MAP (\bs. ht_scale_unpack bs 256)
      (MAP (MAP val) (ht_scale_files (read memory s) ptr ws axs vectors)) =
    CONS (MAP val ws) (APPEND (ht_xa_vectors axs) (ht_td_words vectors))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sg_goal;ht_xa_views] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> MAP_EVERY (fun k ->
    STRIP_ASSUME_TAC(MP (SPEC k th) (EQT_ELIM(NUM_REDUCE_CONV (mk_comb(mk_comb(`(<)`,k),`3`))))))
     [`0`;`1`;`2`]) THEN
  REWRITE_TAC[ht_scale_files;ht_scale_items;ht_xa_vectors;MAP;APPEND;FST;SND] THEN
  ASM_SIMP_TAC[HT_SCALE_UNPACK;CONS_11] THEN MATCH_MP_TAC HT_SCALE_ROWS THEN
  EXISTS_TAC `vr:int64` THEN ASM_REWRITE_TAC[]);;
