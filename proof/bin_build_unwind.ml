(* The pending frame has two states. A completed left child or the
   variable of an abstraction occupies its second word when ready. *)
needs "../../proof/bin_build_insert.ml";;

let HT_BB_TAG = prove
 (`!i bits. val (i:int32) < 134217728 ==>
    ht_seek_low (ht_bb_tag i bits) = i /\ ~bit 30 (ht_bb_tag i bits) /\
    ht_seek_low (ht_bb_ready (ht_bb_tag i bits)) = i /\
    bit 30 (ht_bb_ready (ht_bb_tag i bits)) /\ ~bit 29 (ht_bb_ready (ht_bb_tag i bits)) /\
    ht_seek_low (ht_bb_close (ht_bb_tag i bits)) = i /\
    bit 30 (ht_bb_close (ht_bb_tag i bits)) /\ bit 29 (ht_bb_close (ht_bb_tag i bits))`,
  REWRITE_TAC[ht_seek_low;ht_bb_tag;ht_bb_ready;ht_bb_close] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_and (i:int32) (word 134217727) = i` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `134217727 = 2 EXP 27 - 1`] THEN
    REWRITE_TAC[WORD_AND_MASK_WORD;ARITH_RULE `2 EXP 27 = 134217728`] THEN
    ASM_SIMP_TAC[MOD_LT;WORD_VAL];ALL_TAC] THEN
  POP_ASSUM (SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let HT_BB_UNWIND = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path h x y s goal.
    ht_bb_done pc D n p g b (CONS (h,x) path) y s /\
    (!t. D n p g b path t /\ LENGTH path < 134217728 /\
         read RIP t = word(pc+(if bit 30 h then 277 else 245)) /\ read R10 t = word(LENGTH path) /\
         read RCX t = word_zx (ht_seek_low h) /\ read R11 t = word_zx h /\ read RAX t = word_zx y /\
         read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 4)) t = x
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_bb_done;LENGTH;ADD1;WORD_ADD] THEN STRIP_TAC THEN
  ht_bb_get "s" THEN HT_BIN_HAVE HT_BB_HOLD_POP THEN
  SUBGOAL_THEN `LENGTH(path:(int32#int32)list) <= 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`work:int64`;ht_bb_used;`h:int32`;`word_zx (y:int32):int64`] HT_BB_POP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_MT_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[WORD_ADD];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_regs` (ASSUME_TAC o MATCH_MP HT_BB_READ_KEEP) THEN
  ht_mt_reg `ht_bb_keep` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BB_OUTSIDE) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GSYM WORD_ADD] THEN
  ht_bb_use HT_BB_HOLD_READ (ht_bb_args @ [`s:x86state`;ht_bb_t]));;

let HT_BB_RETURN_ROW = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i h x y tm s goal.
    ht_bb_done pc D n p g b (CONS (h,x) path) y s /\ ht_seek_low h = i /\ bit 30 h /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_bin_live 1 n p y /\
    ht_bb_pair g h x y tm /\ ht_bb_result es bits mask g b (g i) tm /\
    ht_bb_bad pc K goal /\ ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_use HT_BB_UNWIND (ht_bb_args @ [`h:int32`] @ ht_mt_xy @ ht_mt_end) THEN
  X_GEN_TAC ht_bb_t THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ht_bb_use HT_BB_RESERVE (ht_bb_args @ ht_bb_ihxy @ ht_bb_tail));;
