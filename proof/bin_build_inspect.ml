(* The fast left descent enters at +37, omitting a redundant mask
   test. The result is valid whether or not the mask had a hit. *)
needs "../../proof/bin_build_stream.ml";;

let HT_BB_INSPECT = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i s goal.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+37) /\
    read RCX s = word_zx i /\ read RAX s = word_shl (word_zx i) 4 /\
    ht_bin_live 1 n p i /\ ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal /\
    (!u. ~(val u < 1610612736) ==> ht_bb_new pc nodes D n p g b path i u goal)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_first THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`i:int32`;`u:int32`;ht_bb_used] HT_BB_ACTIVE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `val(u:int32) < 1610612736` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ht_bb_read "s" THENL
   [ht_bb_use HT_BB_VARIABLE (ht_bb_args @ [`i:int32`;`u:int32`] @ ht_bb_tail);
    ht_bb_use HT_BB_STREAM (ht_bb_args @ [`i:int32`;`u:int32`] @ ht_bb_tail) THENL
     [ASM_REWRITE_TAC[ht_bb_focus] THEN
      ht_bb_use HT_BB_HEAD_KEEP (ht_bb_args @ [`i:int32`;`u:int32`;`s:x86state`;ht_bb_t]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let HT_BB_ROUTE = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i s goal.
    ht_bb_at pc D n p g b path i s /\ ht_bin_live 1 n p i /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal /\
    (!u. ~(val u < 1610612736) ==> ht_bb_new pc nodes D n p g b path i u goal)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_at] THEN STRIP_TAC THENL
   [ALL_TAC;ht_bb_use HT_BB_INSPECT (ht_bb_args @ [`i:int32`] @ ht_mt_end)] THEN
  ht_bb_get "s" THEN ht_bb_first THEN
  ht_mt_reg `ht_mm_mem` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_mm_mem]) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`ctx:int64`;`i:int32`;`mask:int64`;
    `f:int64`;ht_bb_used] HT_BB_VISIT) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `word_and (f:int64) mask = word 0` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ht_bb_read "s" THENL
   [ht_bb_answer_tac (ht_bb_np @ ht_bb_gb @ [`i:int32`;ht_bb_t]) THEN
    MATCH_MP_TAC HT_BB_SKIP THEN EXISTS_TAC `f:int64` THEN ht_mt_done_tac;
    ht_bb_use HT_BB_INSPECT (ht_bb_args @ [`i:int32`] @ ht_bb_tail)]);;
