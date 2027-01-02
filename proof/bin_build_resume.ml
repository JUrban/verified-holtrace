(* The depth restored on re-entry is the depth that was saved on the
   request. A resumed result is a live untagged node in the same graph. *)
needs "../../proof/bin_build_transfer.ml";;

let HT_BB_UNMARK = prove
 (`!j. val (j:int32) < 134217728 ==>
     word_and (ht_seek_mark j) (word 2147483647) = j`,
  REWRITE_TAC[ht_seek_mark] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_seek_low (ht_seek_mark j) = j` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[HT_SEEK_MARK];REWRITE_TAC[ht_seek_low;ht_seek_mark] THEN CONV_TAC WORD_BLAST]);;

let HT_BB_DEPTH = prove
 (`!k. k <= 134217728 ==>
     word_zx (word k:int32):int64 = word k /\ word_zx (word k:int64):int32 = word k`,
  REWRITE_TAC[word_zx;VAL_WORD;DIMINDEX_32;DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let HT_BB_CONTINUE = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b path j s goal.
    E n p g b path s /\ ht_bb_entry pc stack ra nodes nt ctx ctl work (ht_seek_mark j) s /\
    read (memory :> bytes32 (word_add ctl (word 52))) s = word(LENGTH path) /\
    ht_bin_live 1 n p j /\
    (!t. ht_bb_done pc D n p g b path j t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  ht_bb_link_use HT_BB_INVOKE (ht_bb_args @ [`ht_seek_mark j`] @ ht_mt_end) THEN
  X_GEN_TAC ht_bb_t THEN ASM_REWRITE_TAC[HT_SEEK_MARK] THEN STRIP_TAC THEN
  ht_bb_get "t" THEN
  ht_mt_reg `ht_bin_graph` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
  HT_BIN_HAVE HT_BIN_LIVE THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctl:int64`;`ht_seek_mark j`;
     `word(LENGTH(path:(int32#int32)list)):int32`] HT_BB_RESUME) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN ht_bb_read "t" THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ht_bb_done;HT_BB_DEPTH;HT_BB_UNMARK]);;

let HT_BB_YIELD = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b path i j s goal.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+660) /\
    read RCX s = word_zx (i:int32) /\ read RAX s = word_zx (j:int32) /\
    (!t. E n p g b path t /\ ht_bb_exit stack ra (word_join i j) t /\
         read (memory :> bytes32 (word_add ctl (word 52))) t = word(LENGTH path)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN
  MP_TAC (SPECL [`pc:num`;`ctl:int64`;`i:int32`;`j:int32`;ht_bb_used] HT_BB_REQUEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN
  ht_bb_link_use HT_BB_RESTORE (ht_bb_args @ [`word_join (i:int32) (j:int32):int64`] @ ht_bb_tail) THENL
   [ht_bb_use HT_BB_HOLD_BUFFER (ht_bb_args @ [`s:x86state`;ht_bb_t]) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HT_BB_DEPTH]]);;

let ht_bb_service = new_definition
 `ht_bb_service pc stack ra nodes nt ctx ctl work E bits mask goal <=>
    !n p (g:int32->ht_plain_tm) b (path:(int32#int32)list) i j t.
      E n p g b path t /\ ht_bb_exit stack ra (word_join i j) t /\
      read (memory :> bytes32 (word_add ctl (word 52))) t = word(LENGTH path) /\
      ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
      (!c u. E n p g c path u /\ ht_bb_entry pc stack ra nodes nt ctx ctl work (ht_seek_mark j) u /\
             read (memory :> bytes32 (word_add ctl (word 52))) u = word(LENGTH path) /\
             ht_mb_extends b c /\ ht_mb_match bits mask g c (g i) (g j)
             ==> eventually x86 goal u)
      ==> eventually x86 goal t`;;

let HT_BB_SERVICE = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !goal. ht_bb_service pc stack ra nodes nt ctx ctl work E bits mask goal
           ==> ht_bb_ask pc D bits mask goal`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_bb_ask] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_link_use HT_BB_YIELD (ht_bb_args @ ht_mt_ij @ ht_mt_end) THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_service` (fun th -> MATCH_MP_TAC(SPECL (ht_bb_args @ ht_mt_ij @ [ht_bb_t])
    (REWRITE_RULE[ht_bb_service] th))) THEN ht_mt_done_tac THEN
  MAP_EVERY X_GEN_TAC [`c:ht_match_book`;`u:x86state`] THEN STRIP_TAC THEN
  ht_bb_link_use HT_BB_CONTINUE (ht_bb_np @ [`g:int32->ht_plain_tm`;`c:ht_match_book`;
    ht_mt_path_arg;`j:int32`;`u:x86state`;ht_bb_goal]) THEN
  X_GEN_TAC `v:x86state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `c:ht_match_book`) THEN ht_mt_done_tac);;
