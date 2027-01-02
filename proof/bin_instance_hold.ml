(* A match may replace the book while the stack and both input cursors
   are suspended. Only the matching theorem can supply the new book. *)
needs "../../proof/bin_instance_frame.ml";;

let HT_BI_HOLD = prove
 (`!nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H K n p g b c path s t ws.
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path s /\
    ht_bin_preserve ws s t /\ ht_bi_quiet nodes nt ctl work ws /\ K t /\
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g c /\ ht_mm_mem ctx st mask c t
    ==> ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K n p g c path t /\
        read (memory :> bytes32 (word_add ctl (word 52))) t =
        read (memory :> bytes32 (word_add ctl (word 52))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_hold;ht_bb_data;ht_bi_quiet;ALLPAIRS] THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_BB_BORROW THEN HT_BIN_HAVE HT_BB_MEMORY THEN
  HT_BIN_HAVE HT_BB_CONTROL_MEMORY THEN HT_BIN_HAVE HT_BIN_OUTSIDE THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ctl:int64,8)) ws /\
                ALL (nonoverlapping (word_add ctl (word 8),32)) ws /\
                ALL (nonoverlapping (word_add ctl (word 52),4)) ws` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
       [GSYM(CONJUNCT1 WORD_ADD_0)];ALL_TAC;ALL_TAC] THEN
     MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `56` THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC HT_BIN_GRAPH_FRAME;
    FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM (SPECL [`work:int64`;ht_mt_path_arg] th)]) THEN
    MATCH_MP_TAC HT_BB_PATH_ZONE;
    FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM (SPECL [`ctl:int64`;`n:num`;`p:num`] th)]) THEN
    MATCH_MP_TAC HT_BB_COUNTS_KEEP;
    FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM (SPECL [`ctl:int64`;`refs:int64#int64`;`hints:int64#int64`] th)]) THEN
    MATCH_MP_TAC HT_BB_FEED_KEEP;
    ht_mt_reg `ht_bin_outside` (MATCH_MP_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_outside]) THEN
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[ALLPAIRS]);;

let HT_BI_SAME = prove
 (`!nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H K n p g b path s t ws.
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path s /\
    ht_bin_preserve ws s t /\ ht_bi_quiet nodes nt ctl work ws /\ K t /\
    ALL (nonoverlapping (ctx,1074069568)) ws
    ==> ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K n p g b path t /\
        read (memory :> bytes32 (word_add ctl (word 52))) t =
        read (memory :> bytes32 (word_add ctl (word 52))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_hold` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_hold;ht_bb_data]) THEN
  HT_BIN_HAVE HT_MM_MEM_KEEP THEN
  MATCH_MP_TAC (INST [`b:ht_match_book`,`c:ht_match_book`] (SPEC_ALL HT_BI_HOLD)) THEN
  ASM_REWRITE_TAC[]);;
