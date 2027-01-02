(* Inserting a binder appends to the same list that the matcher uses.
   The allocation path temporarily separates counts from graph size. *)
needs "../../proof/bin_build_state.ml";;

let HT_BB_MEM_PASS = prove
 (subst [`ht_bb_pass_frame`,`ht_mm_pass_frame`] (concl HT_MM_MEM_PASS),
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mm_mem] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th ->
    let keep = MATCH_MP HT_BB_OUTSIDE (MATCH_MP HT_BB_PASS_KEEP th) in
    ASSUME_TAC keep THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_bin_outside] keep) THEN
    ASSUME_TAC(MATCH_MP HT_MM_ARRAY_KEEP keep)) THEN
  MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPECL [`ctx:int64`;`LENGTH(ht_mb_passed b)`] HT_MM_PASS_SPACE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC ht_mm_new THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  TRY (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
       FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_MM_CELL_KEEP THEN
  MAP_EVERY EXISTS_TAC [`ht_mm_pass_writes ctx (word(LENGTH(ht_mb_passed b)))`;`s:x86state`] THEN
  ASM_SIMP_TAC[]);;

let HT_BB_HOLD_PASS = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t i f x a.
    D n p g b path s /\ ht_bin_live 1 n p i /\ g i = HVarM (ht_user x) a /\
    ht_bin_filter bits (g i) f /\ LENGTH(ht_mb_passed b) < 16384 /\
    ht_bb_pass_frame ctx (word(LENGTH(ht_mb_passed b))) s t /\
    read (memory :> bytes32 (ht_mm_list ctx (word(LENGTH(ht_mb_passed b))) 64)) t = i /\
    read (memory :> bytes32 (word_add ctx (word 32))) t =
      word_add (word(LENGTH(ht_mb_passed b))) (word 1) /\
    read (memory :> bytes64 (word_add ctx (word 16))) t = word_or (ht_mb_binders b) f
    ==> D n p g (ht_mb_pass b i f) path t`,
  ht_bb_begin THEN ht_bb_unpack_layout THEN
  ht_mt_reg `ht_bb_data` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_data]) THEN
  MP_TAC(SPECL [`ctx:int64`;`LENGTH(ht_mb_passed b)`] HT_BB_PASS_ZONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> FIRST_ASSUM (ASSUME_TAC o MATCH_MP th)) THEN
  HT_BIN_HAVE HT_BB_MEM_PASS THEN HT_BIN_HAVE HT_MB_VALID_PASS THEN
  REWRITE_TAC[ht_bb_data] THEN ht_bb_transfer ht_bb_ws_ctx);;

let ht_bb_pending = new_definition
 `ht_bb_pending nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K n p g b path n' p' s <=>
    ht_bb_data nodes nt ctx work st mask es bits table limit leaf var K n p g b path s /\
    ht_bb_counts ctl n' p' s /\ ht_bb_feed ctl refs hints s`;;

let HT_BB_HOLD_ALLOC = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t n' p'. D n p g b path s /\ ht_bb_alloc ctl s t /\ ht_bb_counts ctl n' p' t
      ==> ht_bb_pending nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K
                        n p g b path n' p' t`,
  ht_bb_begin THEN HT_BIN_HAVE HT_BB_ALLOC_ZONE THEN HT_BIN_HAVE HT_BB_CTL_DATA THEN
  HT_BIN_HAVE (last(CONJUNCTS HT_BB_CTL_KEEP)) THEN ASM_REWRITE_TAC[ht_bb_pending] THEN
  MATCH_MP_TAC HT_BB_FEED_KEEP THEN MAP_EVERY EXISTS_TAC [`[(ctl:int64,8)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC);;

let HT_BB_HOLD_WRITE = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path n' p' s t z term.
    ht_bb_pending nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K
                  n p g b path n' p' s /\
    ht_bin_fresh 1 n p z n' p' /\ ht_bb_write nodes nt z s t /\
    ht_bin_graph es bits table limit leaf n' p' (ht_bin_add g z term) (ht_bin_rows nodes nt t) /\
    (!x a. ~(term = HVarM (ht_user x) a))
    ==> D n' p' (ht_bin_add g z term) b path t`,
  ht_bb_begin THEN ht_bb_unpack_layout THEN
  ht_mt_reg `ht_bb_pending` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_pending;ht_bb_data]) THEN
  SUBGOAL_THEN `val(z:int32) < 134217728` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_fresh]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`nodes:int64`;`nt:int64`;`z:int32`] HT_BB_WRITE_ZONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> FIRST_ASSUM (ASSUME_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[ht_bb_data] THEN REPEAT CONJ_TAC THEN
  TRY (MATCH_MP_TAC HT_BIN_LABELS_ADD THEN MAP_EVERY EXISTS_TAC [`n:num`;`p:num`] THEN
       ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC HT_BB_VALID THEN MAP_EVERY EXISTS_TAC
       [`ht_bin_live 1 n p`;`g:int32->ht_plain_tm`] THEN ASM_SIMP_TAC[HT_BB_GROWTH] THEN NO_TAC) THEN
  ht_bb_transfer ht_bb_ws_rows);;
