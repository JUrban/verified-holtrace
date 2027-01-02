(* The shared prefix of the two new-node branches. Reference hints
   discharge the same continuation without traversing the children. *)
needs "../../proof/bin_build_candidate.ml";;

let ht_bb_focus = new_definition
 `ht_bb_focus nodes D (n:num) (p:num) (g:int32->ht_plain_tm) (b:ht_match_book)
             (path:(int32#int32)list) i head s <=>
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RCX s = word_zx i /\
    read R12 s = word_zx head /\ read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = head`;;

let ht_bb_new = new_definition
 `ht_bb_new pc nodes D n p g b path i head goal <=>
    !t. ht_bb_focus nodes D n p g b path i head t /\ read RIP t = word(pc+97)
        ==> eventually x86 goal t`;;

let HT_BB_HEAD_KEEP = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head s t.
    D n p g b path s /\ ht_bin_live 1 n p i /\
    read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = head /\
    (ht_bb_regs s t \/ ht_bb_control ctl s t)
    ==> read (memory :> bytes32 (ht_bin_slot nodes i 0)) t = head`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ht_bb_get "s" THEN ht_bb_spaces THEN
  SUBGOAL_THEN `ht_bb_keep [(ctl:int64,56)] s t` ASSUME_TAC THENL
   [FIRST_X_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
     [HT_BIN_HAVE HT_BB_READ_KEEP THEN MATCH_MP_TAC HT_BB_KEEP_MORE THEN
      EXISTS_TAC ht_bb_ws_empty THEN ASM_REWRITE_TAC[ALL];HT_BIN_HAVE HT_BB_CONTROL_ZONE];ALL_TAC] THEN
  ht_mt_reg `ht_bb_keep` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BB_OUTSIDE) THEN
  ht_bb_unpack_layout THEN
  ht_mt_reg `ht_bin_graph` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
  HT_BIN_HAVE HT_BIN_LIVE THEN
  SUBGOAL_THEN `nonoverlapping (ht_bin_slot nodes i 0,4) (ctl:int64,56)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_bin_slot;ADD_CLAUSES] THEN NONOVERLAPPING_TAC;ASM_SIMP_TAC[]]);;

let ht_bb_focus_args = ht_bb_args @ [`i:int32`;`head:int32`];;
let ht_bb_header =
  ht_bb_use HT_BB_HEAD_KEEP (ht_bb_focus_args @ [`s:x86state`;ht_bb_t]) THEN
  REWRITE_TAC[ht_bb_control] THEN ht_bb_solve;;

let HT_BB_PICK = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head s goal (left:int32) buf.
    ht_bb_focus nodes D n p g b path i head s /\ read RIP s = word(pc+71) /\
    read R11 s = word_zx left /\ read RAX s = buf /\
    ht_bin_live 1 n p i /\ ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal /\
    ht_bb_new pc nodes D n p g b path i head goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_focus] THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN
  MP_TAC (SPECL [`pc:num`;`ctl:int64`;`word_zx (i:int32):int64`;`word_zx (head:int32):int64`;
    ht_bb_used;`left:int32`;`buf:int64`] HT_BB_HINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `bit 1 (buf:int64)` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `D (n:num) (p:num) (g:int32->ht_plain_tm) (b:ht_match_book) (path:(int32#int32)list) (t:x86state):bool` ASSUME_TAC THENL
   [ht_bb_use HT_BB_HOLD_BUFFER (ht_bb_args @ [`s:x86state`;ht_bb_t]) THEN ASM_REWRITE_TAC[];ALL_TAC]) THENL
   [ht_bb_use HT_BB_REFERENCE (ht_bb_args @ [`i:int32`] @ ht_bb_tail);
    ht_mt_reg `ht_bb_new` (MATCH_MP_TAC o REWRITE_RULE[ht_bb_new]) THEN
    ASM_REWRITE_TAC[ht_bb_focus] THEN ht_bb_header]);;

let HT_BB_FILL = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head s goal.
    ht_bb_focus nodes D n p g b path i head s /\ read RIP s = word(pc+575) /\
    ht_bin_live 1 n p i /\ ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal /\
    ht_bb_new pc nodes D n p g b path i head goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_focus] THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN
  ht_mt_reg `ht_bb_feed` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_feed]) THEN
  ABBREV_TAC `ptr = read (memory :> bytes64 (word_add ctl (word 24))) (s:x86state)` THEN
  ABBREV_TAC `buf = read (memory :> bytes64 ptr) (s:x86state)` THEN
  MP_TAC (SPECL [`pc:num`;`ctl:int64`;`word_zx (i:int32):int64`;`word_zx (head:int32):int64`;
    ht_bb_used;`ptr:int64`;`SND(hints:int64#int64)`;`buf:int64`] HT_BB_REFILL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `val(ptr:int64) < val(SND(hints:int64#int64))` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ht_bb_use HT_BB_PICK (ht_bb_focus_args @ ht_bb_tail @ [`word 32:int32`;`buf:int64`]) THENL
     [ASM_REWRITE_TAC[ht_bb_focus] THEN CONJ_TAC THENL
       [ht_bb_control_tac THEN MATCH_MP_TAC HT_BB_FEED_HINT THEN
        MAP_EVERY EXISTS_TAC [`ptr:int64`;`s:x86state`] THEN ASM_REWRITE_TAC[];
        ht_bb_header];
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV];
    ht_bb_stop_control]);;

let HT_BB_STREAM = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head s goal.
    ht_bb_focus nodes D n p g b path i head s /\ read RIP s = word(pc+54) /\
    ht_bin_live 1 n p i /\ ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal /\
    ht_bb_new pc nodes D n p g b path i head goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_focus] THEN STRIP_TAC THEN
  ht_bb_get "s" THEN
  ABBREV_TAC `left = read (memory :> bytes32 (word_add ctl (word 48))) (s:x86state)` THEN
  ABBREV_TAC `buf = read (memory :> bytes64 (word_add ctl (word 40))) (s:x86state)` THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctl:int64`;`word_zx (i:int32):int64`;`word_zx (head:int32):int64`;
    ht_bb_used;`left:int32`;`buf:int64`] HT_BB_BUFFER) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `left:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ht_bb_read "s" THENL
   [ht_bb_use HT_BB_FILL (ht_bb_focus_args @ ht_bb_tail);
    ht_bb_use HT_BB_PICK (ht_bb_focus_args @ ht_bb_tail @ [`left:int32`;`buf:int64`])] THEN
  ASM_REWRITE_TAC[ht_bb_focus] THEN ht_bb_header);;
