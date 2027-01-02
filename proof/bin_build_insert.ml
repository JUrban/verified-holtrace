(* The reserved row becomes live exactly when all four fields have
   been written. Re-read the children in the current graph, since the
   right child can itself allocate any number of rows. *)
needs "../../proof/bin_build_row.ml";;

let ht_bb_dest = `ht_bin_dest (word n) (word p) h`;;
let ht_bb_next = [`ht_bin_next_n (word n) h`;`ht_bin_next_p (word p) h`];;
let ht_bb_ihxy = [`i:int32`;`h:int32`;`x:int32`;`y:int32`;`tm:ht_plain_tm`];;

let HT_BB_INSERT = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i h x y tm n' p' z s goal.
    ht_bb_pending nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K
                  n p g b path n' p' s /\
    read RIP s = word(pc+306) /\ read R10 s = word(LENGTH path) /\
    read RCX s = word_zx i /\ read R11 s = word_zx h /\ read R12 s = word_zx x /\
    read RAX s = word_zx y /\ read R13 s = word_zx z /\
    ht_bin_live 1 n p i /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    ht_bb_pair g h x y tm /\ ht_bb_result es bits mask g b (g i) tm /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_pending` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_pending;ht_bb_data]) THEN
  ht_bb_spaces THEN
  ht_mt_reg `ht_bb_context` (fun th ->
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP (el 1 (CONJUNCTS(REWRITE_RULE[ht_bb_context] th))))) THEN
  ht_mt_reg `ht_bb_layout` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bb_layout]) THEN
  ht_mt_reg `ht_mm_mem` (ASSUME_TAC o el 1 o CONJUNCTS o REWRITE_RULE[ht_mm_mem]) THEN
  MAP_EVERY (fun j -> ASSUME_TAC (CONJUNCT1(REWRITE_RULE[ht_bin_child] (ASSUME
   (vsubst [j,`j:int32`] `ht_bin_child n p g z j (g j)`))))) ht_mt_xy THEN
  ht_bb_first THEN
  ht_bb_node "s" `x:int32` `ux:int32` `vx:int32` `kx:int32` `fx:int64` THEN
  ht_bb_node "s" `y:int32` `uy:int32` `vy:int32` `ky:int32` `fy:int64` THEN
  HT_BIN_HAVE HT_BB_DEST_SPACE THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`ctx:int64`;`i:int32`;`h:int32`;
    `x:int32`;`y:int32`;`z:int32`;`k:int32`;ht_bb_used;`fx:int64`;`fy:int64`;`f:int64`;
    `ht_mb_values b`] HT_BB_WRITE) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ALLPAIRS]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN ASM_SIMP_TAC[ALLPAIRS];
    DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN
  HT_BIN_HAVE (INST [`f:int64`,`fp:int64`] (SPEC_ALL HT_BB_ADD)) THEN
  MATCH_MP_TAC(SPEC_ALL HT_BB_ADDED) THEN ht_mt_done_tac THEN
  ht_bb_use HT_BB_HOLD_WRITE
    (ht_bb_args @ [`n':num`;`p':num`;`s:x86state`;ht_bb_t;`z:int32`;`tm:ht_plain_tm`]));;

let HT_BB_RESERVE = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i h x y tm s goal.
    D n p g b path s /\ read RIP s = word(pc+277) /\ read R10 s = word(LENGTH path) /\
    read RCX s = word_zx i /\ read R11 s = word_zx h /\ read RAX s = word_zx y /\
    read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 4)) s = x /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_bin_live 1 n p y /\
    ht_bb_pair g h x y tm /\ ht_bb_result es bits mask g b (g i) tm /\
    ht_bb_bad pc K goal /\ ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN
  ht_mt_reg `ht_bin_graph` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
  ht_mt_reg `ht_bb_counts` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_counts]) THEN
  MP_TAC (SPECL [`pc:num`;`ctl:int64`;`work:int64`;ht_bb_used;`word_zx (i:int32):int64`;
    `h:int32`;`x:int32`;`y:int32`;`word n:int32`;`word p:int32`] HT_BB_ALLOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `ht_bb_enough h (word n) (word p) x y` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL HT_BB_FRESH)) THEN
    ANTS_TAC THENL [ht_mt_done_tac;STRIP_TAC] THEN
    ht_bb_use HT_BB_INSERT (ht_bb_args @ ht_bb_ihxy @ ht_bb_next @ [ht_bb_dest] @ ht_bb_tail) THENL
     [ht_bb_use HT_BB_HOLD_ALLOC (ht_bb_args @ [`s:x86state`;ht_bb_t] @ ht_bb_next) THEN
      MATCH_MP_TAC HT_BB_COUNTS THEN ht_mt_done_tac;
      ASM_REWRITE_TAC[ht_bin_dest]];
    HT_BIN_HAVE HT_BB_ALLOC_ZONE THEN ht_bb_bad_tac THEN ht_bb_transfer ht_bb_ws_ctl]);;
