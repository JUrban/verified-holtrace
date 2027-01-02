(* The instruction path from a reference hint to a typed match
   request. A rejection may leave the control block partially updated. *)
needs "../../proof/bin_build_variable.ml";;

let HT_BB_WORD = prove
 (`!n p. ht_bin_bounds 1 n p ==> val(word n:int32) = n /\ val(word p:int32) = p`,
  REWRITE_TAC[ht_bin_bounds;VAL_WORD;DIMINDEX_32] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let ht_bb_solve = REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC;DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                                 DISJ2_TAC]);;

let ht_bb_fail_read = STRIP_TAC THEN ht_bb_read "s" THEN ht_bb_get "t" THEN ht_bb_bad_tac;;

let HT_BB_TYPES = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i j s goal.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+650) /\
    read RCX s = word_zx i /\ read RAX s = word_zx j /\ ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_first THEN
  ht_bb_node "s" `j:int32` `r:int32` `w:int32` `l:int32` `a:int64` THEN
  HT_BIN_CHAIN_TAC (SPECL ([`pc:num`;`nt:int64`] @ ht_mt_ij @ [ht_bb_used;`k:int32`;`l:int32`])
                     HT_BB_EQUAL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `l:int32 = k` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ht_bb_read "s" THEN ht_bb_ask_tac `j:int32` THEN ASM_MESON_TAC[];
    ht_bb_fail_read]);;

let HT_BB_ID = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i (j:int32) s goal.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+628) /\
    read RCX s = word_zx i /\ read RAX s = word_zx j /\ ht_bin_live 1 n p i /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_mt_reg `ht_bb_counts` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_counts]) THEN
  ht_mt_reg `ht_bin_graph` (STRIP_ASSUME_TAC o MATCH_MP HT_BB_WORD o
     CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctl:int64`;`word_zx (i:int32):int64`;ht_bb_used;`j:int32`;
                            `word n:int32`;`word p:int32`] HT_BB_LIVE) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `ht_bin_live 1 n p j` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ht_bb_read "s" THEN ht_bb_use HT_BB_TYPES (ht_bb_args @ ht_mt_ij @ ht_bb_tail);
    ht_bb_fail_read]);;

let HT_BB_STOP_CONTROL = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t goal.
    D n p g b path s /\ ht_bb_control ctl s t /\ read RIP t = word(pc+673) /\ ht_bb_bad pc K goal
    ==> eventually x86 goal t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN HT_BIN_HAVE HT_BB_CONTROL_ZONE THEN
  ht_bb_bad_tac THEN ht_bb_transfer ht_bb_ws_ctl);;

let ht_bb_control_tac =
  ht_bb_use HT_BB_HOLD_CONTROL (ht_bb_args @ [`s:x86state`;ht_bb_t]) THEN
  TRY (REWRITE_TAC[ht_bb_control] THEN ht_bb_solve);;

let ht_bb_stop_control =
  ht_bb_use HT_BB_STOP_CONTROL (ht_bb_args @ [`s:x86state`] @ ht_bb_tail) THEN
  REWRITE_TAC[ht_bb_control] THEN ht_bb_solve;;

let HT_BB_REFERENCE = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i s goal.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+607) /\
    read RCX s = word_zx i /\ ht_bin_live 1 n p i /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN
  ht_mt_reg `ht_bb_feed` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_feed]) THEN
  ABBREV_TAC `ptr = read (memory :> bytes64 (word_add ctl (word 8))) (s:x86state)` THEN
  ABBREV_TAC `j = read (memory :> bytes32 ptr) (s:x86state)` THEN
  MP_TAC (SPECL [`pc:num`;`ctl:int64`;`word_zx (i:int32):int64`;ht_bb_used;`ptr:int64`;
    `SND(refs:int64#int64)`;`j:int32`] HT_BB_FETCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `val(ptr:int64) < val(SND(refs:int64#int64))` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ht_bb_use HT_BB_ID (ht_bb_args @ ht_mt_ij @ ht_bb_tail) THEN ht_bb_control_tac THEN
    MATCH_MP_TAC HT_BB_FEED_REF THEN MAP_EVERY EXISTS_TAC [`ptr:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    ht_bb_stop_control]);;
