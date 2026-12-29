(* A call may need a smaller stack slice and a shorter vector than
   its caller. This preorder lets the same inclusion justify both
   the callee's separation requirements and the caller's frame. *)
needs "../outer-proof/footprint.ml";;
needs "../outer-proof/tychain.ml";;

let ht_subwrites = new_definition
 `ht_subwrites small large <=>
    !r. ALL (nonoverlapping r) large ==> ALL (nonoverlapping r) small`;;

let HT_SUBWRITES_TRANS = prove
 (`!w v u. ht_subwrites w v /\ ht_subwrites v u ==> ht_subwrites w u`,
  REWRITE_TAC[ht_subwrites] THEN MESON_TAC[]);;

let HT_SUBWRITES_PAIRS = prove
 (`!rs w v. ht_subwrites w v /\ ALLPAIRS nonoverlapping rs v ==> ALLPAIRS nonoverlapping rs w`,
  REWRITE_TAC[ht_subwrites;GSYM ALLPAIRS_MEM;GSYM ALL_MEM] THEN MESON_TAC[]);;

let HT_SUBWRITES_FRAME = prove
 (`!w v s t. ht_subwrites w v /\ ht_protected w s t ==> ht_protected v s t`,
  REWRITE_TAC[ht_protected;ht_subwrites] THEN MESON_TAC[]);;

let HT_SUBWRITES_KNOWN = prove
 (`!layout w v. ht_subwrites w v /\ ht_known_clear layout v ==> ht_known_clear layout w`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear] THEN MESON_TAC[HT_SUBWRITES_PAIRS]);;

let HT_REGIONS_CLEAR = prove
 (`!layout writes. ALLPAIRS nonoverlapping (ht_regions layout) writes ==> ht_known_clear layout writes`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_regions;ht_known_clear;ht_name_regions;ht_type_regions;
    ht_term_regions;ALLPAIRS] THEN
  MAP_EVERY X_GEN_TAC (striplist dest_pair ht_layout_tm) THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[WORD_RULE `(ctx:int64) = word_add ctx (word 0)`];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `152` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;
