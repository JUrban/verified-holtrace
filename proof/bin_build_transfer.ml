(* The pushes at entry and pops at return preserve all live data,
   including any suspended path and the depth used for resumption. *)
needs "../../proof/bin_build_call.ml";;

let HT_BB_BORROW = prove
 (`!ws s t. ht_bin_preserve ws s t ==>
    ?u. ht_bb_keep ws s u /\ read memory u = read memory t`,
  REWRITE_TAC[ht_bb_keep;ht_bin_preserve;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `write memory (read memory t) s:x86state` THEN
  REPEAT STRIP_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN ASM_SIMP_TAC[]);;

let HT_BB_CONTROL_MEMORY = prove
 (`!s t:x86state. read memory s = read memory t ==>
   (!ctl n p. ht_bb_counts ctl n p s = ht_bb_counts ctl n p t) /\
   (!ctl refs hints. ht_bb_feed ctl refs hints s = ht_bb_feed ctl refs hints t)`,
  REWRITE_TAC[ht_bb_counts;ht_bb_feed;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let HT_BB_STACK = prove
 (`!pc stack nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H K n p g b path s t.
    ht_bb_space pc stack nodes nt ctx ctl work /\
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var H n p g b path s /\
    ht_bb_enter_frame stack s t /\ K t ==>
    ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K n p g b path t /\
    read (memory :> bytes32 (word_add ctl (word 52))) t =
    read (memory :> bytes32 (word_add ctl (word 52))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_hold;ht_bb_data;ht_bb_space;ht_bb_zones;ALL] THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_BB_ENTER_KEEP THEN HT_BIN_HAVE HT_BB_BORROW THEN
  HT_BIN_HAVE HT_BB_MEMORY THEN HT_BIN_HAVE HT_BB_CONTROL_MEMORY THEN
  HT_BIN_HAVE HT_BIN_OUTSIDE THEN
  let ws = `[(word_sub stack (word 24):int64,24)]` in
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC HT_BIN_GRAPH_FRAME;
    MATCH_MP_TAC HT_MM_MEM_KEEP;
    FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM (SPECL [`work:int64`;ht_mt_path_arg] th)]) THEN
    MATCH_MP_TAC HT_BB_PATH_ZONE;
    FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM (SPECL [`ctl:int64`;`n:num`;`p:num`] th)]) THEN
    MATCH_MP_TAC HT_BB_COUNTS_KEEP;
    FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM (SPECL [`ctl:int64`;`refs:int64#int64`;`hints:int64#int64`] th)]) THEN
    MATCH_MP_TAC HT_BB_FEED_KEEP;
    ht_mt_reg `ht_bin_outside` (MATCH_MP_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_outside]) THEN
    REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC] THEN
  MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_bb_link_info =
  ht_mt_reg `ht_bb_link` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_link]);;

let HT_BB_ENTRY = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b path i s t.
    E n p g b path s /\ ht_bb_entry pc stack ra nodes nt ctx ctl work i s /\
    ht_bb_saved stack (read R12 s) (read R13 s) (read R14 s) t /\
    read RSP t = word_sub stack (word 24) /\ ht_bb_enter_frame stack s t ==>
    D n p g b path t /\
    read (memory :> bytes32 (word_add ctl (word 52))) t =
    read (memory :> bytes32 (word_add ctl (word 52))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  ht_mt_reg `ht_bb_env` (ASSUME_TAC o last o CONJUNCTS o REWRITE_RULE[ht_bb_env]) THEN
  UNDISCH_THEN `E (n:num) (p:num) (g:int32->ht_plain_tm) (b:ht_match_book)
                  (path:(int32#int32)list) (s:x86state):bool`
    (fun th -> FIRST_ASSUM (fun eq -> let store = REWRITE_RULE[eq] th in
      if fst(strip_comb(concl store)) = `ht_bb_hold` then
        ASSUME_TAC store THEN ASSUME_TAC (hd (CONJUNCTS (REWRITE_RULE[ht_bb_hold;ht_bb_data] store)))
      else failwith "hold")) THEN
  HT_BIN_HAVE HT_BB_IN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BB_STACK THEN MAP_EVERY EXISTS_TAC
   [`pc:num`;`stack:int64`;`ht_bb_caller stack nodes nt ctx ctl work ws e`] THEN ht_mt_done_tac);;

let HT_BB_EXIT = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b path s t. D n p g b path s /\ ht_bb_leave_frame s t /\
    read R12 t = read R12 e /\ read R13 t = read R13 e /\ read R14 t = read R14 e
    ==> E n p g b path t /\
        read (memory :> bytes32 (word_add ctl (word 52))) t =
        read (memory :> bytes32 (word_add ctl (word 52))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  ht_bb_get "s" THEN HT_BIN_HAVE HT_BB_OUT THEN HT_BIN_HAVE HT_BB_LEAVE_KEEP THEN
  HT_BIN_HAVE HT_BB_MEMORY THEN HT_BIN_HAVE HT_BB_CONTROL_MEMORY THEN
  ASM_REWRITE_TAC[ht_bb_hold;ht_bb_data;READ_COMPONENT_COMPOSE]);;

let ht_bb_link_use th args =
  ht_mt_reg `ht_bb_link` (fun e -> MATCH_MP_TAC(SPECL args (MATCH_MP th e))) THEN ht_mt_done_tac;;

let HT_BB_INVOKE = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b path i s goal.
    E n p g b path s /\ ht_bb_entry pc stack ra nodes nt ctx ctl work i s /\
    (!t. D n p g b path t /\ read RCX t = word_zx i /\
       (if bit 31 i then read RIP t = word(pc+196)
        else read RIP t = word(pc+17) /\ read R10 t = word 0) /\
       read (memory :> bytes32 (word_add ctl (word 52))) t =
       read (memory :> bytes32 (word_add ctl (word 52))) s
       ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  ht_mt_reg `ht_bb_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_space]) THEN
  ht_mt_reg `ht_bb_entry` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_entry;C_ARGUMENTS]) THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`read R12 s`;`read R13 s`;`read R14 s`;`i:int32`]
    (REWRITE_RULE[GSYM ht_bb_enter_frame] HT_BB_ENTER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HT_BIN_HAVE HT_BB_ENTRY THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ht_mt_done_tac);;

let HT_BB_RESTORE = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b path r s goal.
    D n p g b path s /\ read RIP s = word(pc+675) /\ read RAX s = r /\
    (!t. E n p g b path t /\ ht_bb_exit stack ra r t /\
       read (memory :> bytes32 (word_add ctl (word 52))) t =
       read (memory :> bytes32 (word_add ctl (word 52))) s
       ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  ht_bb_get "s" THEN
  ht_mt_reg `ht_bb_link` (fun th ->
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_inner] o
      MP (fst(EQ_IMP_RULE(AP_THM (el 1 (CONJUNCTS(REWRITE_RULE[ht_bb_link] th))) `s:x86state`))))) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`read R12 e`;`read R13 e`;
    `read R14 e`;`r:int64`] (REWRITE_RULE[GSYM ht_bb_leave_frame] HT_BB_LEAVE)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_EXIT THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ht_mt_done_tac THEN ASM_REWRITE_TAC[ht_bb_exit]);;
