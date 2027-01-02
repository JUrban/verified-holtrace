(* The loader supplies two spans of whole words. Keep both cursors
   inside them even after an arbitrary sequence of hint choices.
   The buffer and bit count need no invariant for soundness. *)
needs "../../proof/bin_build_keep.ml";;

let ht_bb_span = new_definition
 `ht_bb_span (r:int64#int64) width (ptr:int64) <=>
   val(FST r) <= val ptr /\ ?n. val(SND r) = val ptr + width * n`;;

let ht_bb_feed = new_definition
 `ht_bb_feed ctl refs hints s <=>
    read (memory :> bytes64 (word_add ctl (word 16))) s = SND refs /\
    read (memory :> bytes64 (word_add ctl (word 32))) s = SND hints /\
    ht_bb_span refs 4 (read (memory :> bytes64 (word_add ctl (word 8))) s) /\
    ht_bb_span hints 8 (read (memory :> bytes64 (word_add ctl (word 24))) s)`;;

let ht_bb_counts = new_definition
 `ht_bb_counts ctl n p s <=>
    read (memory :> bytes32 ctl) s = word n /\
    read (memory :> bytes32 (word_add ctl (word 4))) s = word p`;;

let HT_BB_SPAN = prove
 (`!r w ptr. ht_bb_span r w ptr /\ val ptr < val(SND r) ==>
    val ptr + w <= val(SND r) /\ ht_bb_span r w (word_add ptr (word w))`,
  REWRITE_TAC[ht_bb_span] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_eq o concl)) THEN
  SPEC_TAC (`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(ptr:int64) + w <= val(SND(r:int64#int64))` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (ISPEC `SND(r:int64#int64)` VAL_BOUND) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_ADD;VAL_WORD;MOD_LT;ARITH_RULE `a + w <= b /\ b < c ==> w < c`] THEN
  SUBGOAL_THEN `w < 2 EXP dimindex(:64) /\ val(ptr:int64)+w < 2 EXP dimindex(:64)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONJ_TAC THENL [ASM_ARITH_TAC;EXISTS_TAC `n:num` THEN ASM_ARITH_TAC]);;

let HT_BB_FEED_KEEP = prove
 (`!ctl refs hints ws s t.
    ht_bb_feed ctl refs hints s /\ ht_bb_keep ws s t /\
    ALL (nonoverlapping (word_add ctl (word 8),32)) ws
    ==> ht_bb_feed ctl refs hints t`,
  REWRITE_TAC[ht_bb_feed] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BB_OUTSIDE) THEN
  SUBGOAL_THEN
   `!k. k + 8 <= 32 ==> ALL (nonoverlapping (word_add (ctl:int64) (word (8+k)),8)) ws` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD;WORD_ADD_ASSOC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `32` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> MAP_EVERY (fun k ->
    ASSUME_TAC (CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral k) th))) [0;8;16;24]) THEN
  ASM_SIMP_TAC[]);;

let HT_BB_COUNTS_KEEP = prove
 (`!ctl n p ws s t.
    ht_bb_counts ctl n p s /\ ht_bb_keep ws s t /\ ALL (nonoverlapping (ctl,8)) ws
    ==> ht_bb_counts ctl n p t`,
  REWRITE_TAC[ht_bb_counts] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BB_OUTSIDE) THEN
  SUBGOAL_THEN `ALL (nonoverlapping (ctl:int64,4)) ws /\
                 ALL (nonoverlapping (word_add ctl (word 4),4)) ws` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM(CONJUNCT1 WORD_ADD_0)];ALL_TAC] THEN
    MATCH_MP_TAC HT_BIN_SUBRANGE THEN EXISTS_TAC `8` THEN ASM_REWRITE_TAC[ARITH];ASM_SIMP_TAC[]]);;

let ht_bb_feed_update offset others =
  let addr k = mk_comb(mk_comb(`word_add:int64->int64->int64`,`ctl:int64`),
                   mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let spaces = map (fun k ->
    prove(vsubst [addr k,`a:int64`;addr offset,`b:int64`]
           `nonoverlapping (a:int64,8) (b:int64,8)`,NONOVERLAPPING_TAC)) others in
  REWRITE_TAC[ht_bb_feed] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_bin_outside;ALL]
     (MATCH_MP HT_BB_OUTSIDE (MATCH_MP (el 1 (CONJUNCTS HT_BB_CTL_KEEP)) th)))) THEN
  UNDISCH_THEN (vsubst [addr offset,`a:int64`]
    `read (memory :> bytes64 a) (s:x86state) = ptr`)
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  HT_BIN_HAVE HT_BB_SPAN THEN ASM_SIMP_TAC spaces;;

let HT_BB_FEED_REF = prove
 (`!ctl refs hints ptr s t.
    ht_bb_feed ctl refs hints s /\ ht_bb_cursor_frame ctl 8 s t /\
    read (memory :> bytes64 (word_add ctl (word 8))) s = ptr /\ val ptr < val(SND refs) /\
    read (memory :> bytes64 (word_add ctl (word 8))) t = word_add ptr (word 4)
    ==> ht_bb_feed ctl refs hints t`,
  ht_bb_feed_update 8 [16;24;32]);;

let HT_BB_FEED_HINT = prove
 (`!ctl refs hints ptr s t.
    ht_bb_feed ctl refs hints s /\ ht_bb_cursor_frame ctl 24 s t /\
    read (memory :> bytes64 (word_add ctl (word 24))) s = ptr /\ val ptr < val(SND hints) /\
    read (memory :> bytes64 (word_add ctl (word 24))) t = word_add ptr (word 8)
    ==> ht_bb_feed ctl refs hints t`,
  ht_bb_feed_update 24 [8;16;32]);;
