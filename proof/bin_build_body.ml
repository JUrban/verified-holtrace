(* The body is entered with its binder already in the capture book.
   Overflow stops before the write to the binder array. *)
needs "../../proof/bin_build_right.ml";;

let ht_bb_parent_bound =
  ht_mt_reg `ht_bin_graph` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
  MP_TAC (SPECL [`1`;`n:num`;`p:num`;`i:int32`] HT_BIN_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let HT_BB_BODY_PUSH = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i h x v s goal.
    D n p g b path s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+507) /\ read R10 s = word(LENGTH path) /\
    read RCX s = word_zx i /\ read RAX s = word_zx (h:int32) /\ read R12 s = word_zx x /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\ ht_bin_live 1 n p i /\
    (!t. ht_bb_at pc D n p g b (CONS (ht_bb_close h,x) path) v t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN ht_bb_parent_bound THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`work:int64`;`i:int32`;`h:int32`;`x:int32`;
    ht_bb_used;`v:int32`] HT_BB_BODY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ht_bb_push_at `ht_bb_close h` `x:int32`);;

let HT_BB_BODY_START = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head h x v name a s goal.
    D n p g b path s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+472) /\ read R10 s = word(LENGTH path) /\
    read RCX s = word_zx i /\ read RAX s = word_zx (h:int32) /\ read R12 s = word_zx head /\
    read R11 s = word_zx (word(LENGTH(ht_mb_passed b)):int32) /\ LENGTH(ht_mb_passed b) < 16384 /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_seek_low head = x /\ g x = HVarM (ht_user name) a /\
    (!f t. ht_bb_at pc D n p g (ht_mb_pass b x f) (CONS (ht_bb_close h,x) path) v t
           ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN ht_bb_parent_bound THEN
  ht_bb_node "s" `x:int32` `ux:int32` `vx:int32` `kx:int32` `fx:int64` THEN
  ht_mt_reg `ht_mm_mem` (ASSUME_TAC o el 2 o CONJUNCTS o REWRITE_RULE[ht_mm_mem]) THEN
  SUBGOAL_THEN `val(word(LENGTH(ht_mb_passed b)):int32) = LENGTH(ht_mb_passed b)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`ctx:int64`;`head:int32`;`word_zx (i:int32):int64`;
    `word_zx (h:int32):int64`;`word(LENGTH(ht_mb_passed b)):int32`;ht_bb_used;`fx:int64`;
    `ht_mb_binders b`] HT_BB_PASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ht_bb_use HT_BB_BODY_PUSH (ht_bb_np @ [`g:int32->ht_plain_tm`;`ht_mb_pass b x fx`;ht_mt_path_arg;
    `i:int32`;`h:int32`;`x:int32`;`v:int32`] @ ht_bb_tail) THENL
   [ht_bb_use HT_BB_HOLD_PASS (ht_bb_args @ [`s:x86state`;ht_bb_t;`x:int32`;`fx:int64`;
     `name:string`;`a:ht_plain_type`]);
    MP_TAC (SPECL [`ctx:int64`;`LENGTH(ht_mb_passed b)`] HT_BB_PASS_ZONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th ->
       FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL] o MATCH_MP HT_BB_OUTSIDE o
                    MATCH_MP th)) THEN ht_bb_unpack_layout THEN
    SUBGOAL_THEN `nonoverlapping (ht_bin_slot nodes i 4,4) (ctx:int64,1074069568)` ASSUME_TAC THENL
     [REWRITE_TAC[ht_bin_slot] THEN NONOVERLAPPING_TAC;ASM_SIMP_TAC[]];
    ASM_MESON_TAC[]]);;

let HT_BB_BINDER = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head h x v name a s goal.
    ht_bb_focus nodes D n p g b path i head s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+455) /\ read RAX s = word_zx (h:int32) /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_seek_low head = x /\ g x = HVarM (ht_user name) a /\
    ht_bb_bad pc K goal /\
    (!f t. ht_bb_at pc D n p g (ht_mb_pass b x f) (CONS (ht_bb_close h,x) path) v t
           ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_focus] THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]) THEN
  SUBGOAL_THEN `val(word(LENGTH(ht_mb_passed b)):int32) = LENGTH(ht_mb_passed b)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MM_LENGTH THEN ASM_ARITH_TAC;ALL_TAC] THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctx:int64`;`word_zx (i:int32):int64`;`word_zx (h:int32):int64`;
    `word_zx (head:int32):int64`;ht_bb_used;`word(LENGTH(ht_mb_passed b)):int32`] HT_BB_CHECK_PASS) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `LENGTH(ht_mb_passed b) < 16384` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;ht_bb_fail_read] THEN STRIP_TAC THEN ht_bb_read "s" THEN
  ht_bb_use HT_BB_BODY_START (ht_bb_focus_args @ [`h:int32`;`x:int32`;`v:int32`;
    `name:string`;`a:ht_plain_type`] @ ht_bb_tail) THEN
  HT_BIN_HAVE HT_BB_READ_KEEP THEN HT_BIN_HAVE HT_BB_OUTSIDE THEN
  ht_mt_reg `ht_bin_outside` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside;ALL]) THEN ASM_SIMP_TAC[]);;
